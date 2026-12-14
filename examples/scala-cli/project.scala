// The Scala 3 compiler of the lab, with which Stainless is built
//> using scalaOrganization ch.epfl.lara
//> using scala 3.11.0-RC1-bin-20261213-84c455a-NIGHTLY
// The Stainless library, as a binary dependency, and Stainless itself, as a compiler plugin
//> using dep ch.epfl.lara::stainless-library:0.11.5
//> using plugin ch.epfl.lara:::stainless-dotty-plugin:0.11.5
// The plugin verifies the program and removes its ghost code, and enables the compiler options
// Stainless needs. Programs with qualified types may also need `//> using options -Yqualified-types-anf`.
