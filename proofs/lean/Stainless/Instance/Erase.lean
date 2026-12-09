/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Resolve

/-!
# The same up to type instantiation: erased types

Erasing two types that are the same up to type instantiation gives two such types (`tr_erase`).
An erased type has no variable, so the erased types are related in every scope.
-/

namespace Stainless.Instance
open Stainless.Semantics

theorem TRs.append : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ts us ts' us' : List Ty},
    TRs S tys₁ ts tys₂ us → TRs S tys₁ ts' tys₂ us' →
      TRs S tys₁ (append_types ts ts') tys₂ (append_types us us')
  | _, _, _, _, _, _, _, .nil, h => by simpa only [append_types] using h
  | _, _, _, _, _, _, _, .cons h1 h2, h => by
    simp only [append_types]; exact .cons h1 (h2.append h)

mutual
/-- The erasures of two types that are the same up to type instantiation are. -/
theorem tr_erase : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {t u : Ty},
    TR S tys₁ t tys₂ u → ∀ S' : Scope, TR S' tys₁ (erase t) tys₂ (erase u)
  | _, _, _, _, _, .free h1 h2, _ => by simp only [erase]; exact .free h1 h2
  | _, _, _, _, _, .param h1 h2 h3, _ => by simp only [erase]; exact .param h1 h2 h3
  | _, _, _, _, _, .unfoldL h1 he h3, _ => by
    have := tr_erase h3 Scope.none
    rw [he] at this
    rw [show ∀ x, erase (.TypeParameter x) = .TypeParameter x from fun _ => by simp only [erase]]
    exact .unfoldL h1 he this
  | _, _, _, _, _, .unfoldR h1 he h3, _ => by
    have := tr_erase h3 Scope.none
    rw [he] at this
    rw [show ∀ x, erase (.TypeParameter x) = .TypeParameter x from fun _ => by simp only [erase]]
    exact .unfoldR h1 he this
  | _, _, _, _, _, .integerType_, _ => by simp only [erase]; exact .integerType_
  | _, _, _, _, _, .booleanType_, _ => by simp only [erase]; exact .booleanType_
  | _, _, _, _, _, .unitType_, _ => by simp only [erase]; exact .unitType_
  | _, _, _, _, _, .charType_, _ => by simp only [erase]; exact .charType_
  | _, _, _, _, _, .realType_, _ => by simp only [erase]; exact .realType_
  | _, _, _, _, _, .stringType_, _ => by simp only [erase]; exact .stringType_
  | _, _, _, _, _, .bVType_, _ => by simp only [erase]; exact .bVType_
  | _, _, _, _, _, .fPType_, _ => by simp only [erase]; exact .fPType_
  | _, _, _, _, _, .roundingModeType_, _ => by simp only [erase]; exact .roundingModeType_
  | _, _, _, _, _, .propType_, _ => by simp only [erase]; exact .propType_
  | _, _, _, _, _, .tupleType_ h, S' => by simp only [erase]; exact .tupleType_ (trs_erase h S')
  | _, _, _, _, _, .setType_ h, S' => by simp only [erase]; exact .setType_ (tr_erase h S')
  | _, _, _, _, _, .bagType_ h, S' => by simp only [erase]; exact .bagType_ (tr_erase h S')
  | _, _, _, _, _, .mapType_ h1 h2, S' => by
    simp only [erase]; exact .mapType_ (tr_erase h1 S') (tr_erase h2 S')
  | _, _, _, _, _, .functionType_ h1 h2, S' => by
    simp only [erase]; exact .functionType_ (trs_erase h1 S') (tr_erase h2 S')
  | _, _, _, _, _, .aDTType_ h, _ => by
    simp only [erase]; exact .aDTType_ (trs_erase h Scope.all)
  | _, _, _, _, _, .refinementType_ h _, S' => by simp only [erase]; exact tr_erase h S'
  | _, _, _, _, _, .piType_ h1 h2, S' => by
    simp only [erase]; exact .functionType_ (prs_erase h1 S') (tr_erase h2 S')
  | _, _, _, _, _, .sigmaType_ h1 h2, S' => by
    simp only [erase]
    exact .tupleType_ ((prs_erase h1 S').append (.cons (tr_erase h2 S') .nil))
  | _, _, _, _, _, .arrayType_ h, S' => by simp only [erase]; exact .arrayType_ (tr_erase h S')
theorem trs_erase : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ts us : List Ty},
    TRs S tys₁ ts tys₂ us → ∀ S' : Scope, TRs S' tys₁ (erase_all ts) tys₂ (erase_all us)
  | _, _, _, _, _, .nil, _ => by simp only [erase_all]; exact .nil
  | _, _, _, _, _, .cons h1 h2, S' => by
    simp only [erase_all]; exact .cons (tr_erase h1 S') (trs_erase h2 S')
theorem prs_erase : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ps qs : List Param},
    PRs S tys₁ ps tys₂ qs → ∀ S' : Scope, TRs S' tys₁ (erase_params ps) tys₂ (erase_params qs)
  | _, _, _, _, _, .nil, _ => by simp only [erase_params]; exact .nil
  | _, _, _, _, _, .cons h1 h2, S' => by
    simp only [erase_params]; exact .cons (tr_erase h1 S') (prs_erase h2 S')
end

end Stainless.Instance
