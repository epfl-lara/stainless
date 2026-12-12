/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package genc

import scala.collection.mutable.LinkedHashSet

import inox.collections.{orderedGroupBy, toOrderedMap, toOrderedSet, MutableOrderedMap}

/** The rules that give the definitions of the generated C code their names.
 *
 *  GenC keeps the names of the source program. A definition at file scope has
 *  its source name alone when no other definition of the generated program has
 *  that name, and is qualified by the definitions that enclose it otherwise. A
 *  number only tells apart the names that remain equal, those of two overloads
 *  for instance. See [[names]].
 */
private[genc] object CNames:

  /** The source name of a definition and those of the definitions that enclose
   *  it, outermost first.
   */
  final case class Path(name: String, enclosing: Seq[String]):

    /** The name of the definition, qualified by the `level` innermost
     *  definitions that enclose it: `P`, `C_P`, `pkg_C_P` for the class `P` of
     *  the object `C` of the package `pkg`.
     */
    def qualified(level: Int): String = (enclosing.takeRight(level) :+ name).map(clean).mkString("_")

  /** A definition at file scope of the generated program: a function, a class,
   *  a type alias or a global variable.
   *
   *  @param path
   *    the source definition that it comes from
   *  @param types
   *    the types that tell it apart from the other instantiations of its source
   *    definition: the paths of classes, and the names of the other types
   *  @param keepsName
   *    whether it must have its source name in C, because C code that GenC does
   *    not generate refers to it
   */
  final case class Definition(path: Path, types: Seq[Path | String], keepsName: Boolean):

    /** The name of this definition, given the names of the source definitions:
     *  `swap_int32` for the instantiation of `swap` for `Int`.
     */
    def name(qualified: Path => String): String =
      val typeNames: Seq[String] = types.map:
        case path: Path => qualified(path)
        case name: String => name
      (qualified(path) +: typeNames).mkString("_")

  /** The C names of `definitions`, in the same order.
   *
   *    - A definition that keeps its name has its source name.
   *    - Another definition has its source name too, qualified by as few of the
   *      definitions that enclose it as it takes for its name to differ from
   *      the names of `reserved` and from the names of the definitions that
   *      come from other source definitions (see [[qualify]]).
   *    - Both are followed by the names of the types of their instantiation.
   *    - A number is added to the name of a definition that does not keep its
   *      name if an earlier definition has it (see [[Allocator]]).
   *
   *  Two definitions that keep their names can thus have the same name.
   */
  def names(definitions: Seq[Definition], reserved: Set[String]): Seq[String] =
    val qualified: Path => String = qualify(definitions, reserved)
    val allocator: Allocator = new Allocator(reserved)
    for definition <- definitions if definition.keepsName do allocator.keep(definition.name(qualified))
    definitions.map: definition =>
      val name: String = definition.name(qualified)
      if definition.keepsName then name else allocator(name)

  /** The names of the source definitions of `definitions`, each qualified by as
   *  few of the definitions that enclose it as it takes for the names of
   *  `definitions` to differ from the names of `reserved` and from each other.
   *
   *  The source definitions whose names clash are all qualified, except those
   *  of the definitions that keep their names, so that the name of a definition
   *  does not depend on the order of the definitions. The names of two
   *  definitions stay equal when they come from the same source definition, or
   *  when their paths cannot tell them apart.
   */
  def qualify(definitions: Seq[Definition], reserved: Set[String]): Path => String =
    val kept: Set[Path] = definitions.filter(_.keepsName).map(_.path).toOrderedSet
    val levels: MutableOrderedMap[Path, Int] = MutableOrderedMap.empty
    def qualified(path: Path): String = path.qualified(levels.getOrElse(path, 0))
    var changed: Boolean = true
    while changed do
      val clashing: Iterable[Path] = definitions.orderedGroupBy(_.name(qualified)).toSeq.flatMap: (name, sameName) =>
        val paths: Seq[Path] = sameName.map(_.path).distinct
        if reserved(name) || paths.sizeIs > 1 then paths else Seq.empty
      val qualifiable: Set[Path] =
        clashing.filter(path => !kept(path) && levels.getOrElse(path, 0) < path.enclosing.size).toOrderedSet
      qualifiable.foreach(path => levels(path) = levels.getOrElse(path, 0) + 1)
      changed = qualifiable.nonEmpty
    val result: Map[Path, Int] = levels.toOrderedMap
    path => path.qualified(result.getOrElse(path, 0))

  /** Gives names that differ from each other and from the names of `taken`: the
   *  name that is asked for when it is free, and else that name followed by the
   *  first number that makes it free.
   */
  final class Allocator(taken: Iterable[String]):
    private val used: LinkedHashSet[String] = LinkedHashSet.from(taken)

    /** Marks `name` as used, and returns it even if it was used already. */
    def keep(name: String): String =
      used += name
      name

    /** A name that was not used yet, `name` if possible. */
    def apply(name: String): String =
      var candidate: String = name
      var index: Int = 0
      while used(candidate) do
        index += 1
        candidate = s"${name}_$index"
      keep(candidate)

  /** The C identifier closest to `name`: the characters that a C identifier
   *  cannot have are replaced by underscores.
   */
  def clean(name: String): String =
    def validFirst(c: Char): Boolean = c == '_' || c.isLetter
    def validRest(c: Char): Boolean = c == '_' || c.isLetterOrDigit
    val cleaned: String = name.zipWithIndex.map { (c, i) =>
      if (i == 0 && validFirst(c)) || (i > 0 && validRest(c)) then c else '_'
    }.mkString
    if cleaned.nonEmpty then cleaned else "_"

  /** The keywords of C99. */
  private val c99Keywords: String =
    """auto break case char const continue default do double else enum extern float for goto if inline int long
       register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while
       _Bool _Complex _Imaginary"""

  /** The keywords that C11, C23 and GNU C add to those of C99. */
  private val laterKeywords: String =
    """_Alignas _Alignof _Atomic _Generic _Noreturn _Static_assert _Thread_local
       alignas alignof bool constexpr false nullptr static_assert thread_local true typeof typeof_unqual _BitInt
       _Decimal32 _Decimal64 _Decimal128
       asm"""

  /** The keywords of C99, and those that the later versions of C add, so that
   *  the generated code also compiles in the default modes of the compilers.
   */
  val keywords: Set[String] = s"$c99Keywords $laterKeywords".split("\\s+").toSeq.toOrderedSet

  /** The names that the generated code cannot define when it includes the
   *  headers `includes`: the keywords, and the names of the standard headers
   *  among `includes`.
   */
  def reserved(includes: Iterable[String]): Set[String] =
    keywords ++ includes.flatMap(CLibrary.names)
