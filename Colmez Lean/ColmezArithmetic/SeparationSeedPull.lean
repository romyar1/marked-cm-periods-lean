import ColmezArithmetic.SeparationSeedFrame

/-!
# Pulling an analytic frame along a linear map

The lattice need only be mapped into the target lattice. In
particular this applies to [2] on the marked complex fibre.
-/
noncomputable section
open New New.Variety New.RealComplexForm NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X Y : Scheme.{0}} {I J : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {M : LineBundle X J}
    {q : V → (Spec (of ℂ) ⟶ Y)} {N : LineBundle Y I}
    (F : AnalyticFrame p M) (g : Y ⟶ X) (m : V →L[ℂ] V) (he : ∀ z, q z ≫ g = p (m z))

include he in
lemma pull_inside {z : V} {j : J} :
    LandsIn (q z) ((M.pull g).opens j) ↔ LandsIn (p (m z)) (M.opens j) := by
  rw [← he]
  exact landsIn_preimage

def pull : AnalyticFrame q (M.pull g) where
  value z j := F.value (m z) j
  nonzero z j hj := F.nonzero _ j ((pull_inside g m he).mp hj)
  analytic z j hj := (F.analytic _ j ((pull_inside g m he).mp hj)).comp (m.analyticAt z)
  transition z i j hi hj := by
    change F.value (m z) i * M.transition i j _ (q z ≫ g) = F.value (m z) j
    rw [he]
    exact F.transition _ i j ((pull_inside g m he).mp hi) ((pull_inside g m he).mp hj)

variable {Λ Λ' : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}

include he in
lemma pull_multiplier (hm : ∀ l ∈ Λ', m l ∈ Λ) (h : F.Multiplier Λ B χ) :
    (F.pull g m he).Multiplier Λ' (pullForm m B) (χ ∘ m) := by
  intro l hl z j hj
  change F.value (m (z+l)) j = _
  rw [map_add]
  exact h _ (hm _ hl) _ _ ((pull_inside g m he).mp hj)

theorem pull_appell (hm : ∀ l ∈ Λ', m l ∈ Λ) (h : IsAppellHumbert (L := Λ) B χ) :
    IsAppellHumbert (L := Λ') (pullForm m B) (χ ∘ m) where
  re_symm := fun x y => h.re_symm (m x) (m y)
  norm_eq_one := fun l hl => h.norm_eq_one _ (hm l hl)
  semicharacter := fun l hl k hk => by
    simpa only [Function.comp_apply,map_add,riemannForm_def,pullForm_apply_apply] using
      h.semicharacter _ (hm l hl) _ (hm k hk)

end Colmez.Vacuum.AnalyticFrame
