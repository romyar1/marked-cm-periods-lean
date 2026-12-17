import ColmezArithmetic.GoodNakayamaRows
import SharedLean.CM.CyclicAction

/-!
# Lifting a cyclic orbit through an extension of residue fields
-/

noncomputable section
namespace Colmez.Local.Good

open Module SharedLean.CM IsLocalRing
open scoped Classical

variable {A k l V W : Type} [CommRing A] [Field k] [Field l]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module l W]

omit [CommRing A] in
private theorem transfer_span {χ : k →+* l} (f : V →ₛₗ[χ] W)
    (hf : Submodule.span l (Set.range f) = ⊤)
    (v : A → V) (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span l (Set.range fun a => f (v a)) = ⊤ := by
  let D := Submodule.span l (Set.range fun a => f (v a))
  apply eq_top_iff.mpr
  rw [← hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span k (Set.range v) := by rw [hv]; trivial
  change f x ∈ D
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact Submodule.subset_span ⟨a,rfl⟩
  | zero => rw [map_zero]; exact D.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact D.add_mem hx hy
  | smul r _ _ hx => rw [map_smulₛₗ]; exact D.smul_mem _ hx

variable {R T : Type} [CommRing R] [IsLocalRing R] [Fintype T]

/-- A semilinear comparison spanning the special fibre supplies
the integral orbit once the actions agree under comparison. -/
theorem integral_orbit_of_comparison {ρ : A →+* End k V}
    (hρ : CyclicAction ρ) {χ : k →+* ResidueField R}
    (f : V →ₛₗ[χ] (T → ResidueField R))
    (hf : Submodule.span (ResidueField R) (Set.range f) = ⊤)
    (orbit : A → (T → R) → (T → R) → Prop) (ho : ∀ a w, ∃ c, orbit a w c)
    (he : ∀ a v w c, specialVector w = f v → orbit a w c → specialVector c = f (ρ a v)) :
    ∃ (w : T → R) (c : A → T → R),
      (∀ a, orbit a w (c a)) ∧ Submodule.span R (Set.range c) = ⊤ := by
  obtain ⟨v,hv⟩ := hρ
  obtain ⟨w,hw⟩ := specialVector_surjective (f v)
  choose c hc using fun a => ho a w
  have hs (a) : specialVector (c a) = f (ρ a v) := he a v w _ hw (hc a)
  refine ⟨w,c,hc,span_top_of_special c ?_⟩
  simp only [hs]
  exact transfer_span f hf (fun a => ρ a v) hv

end Colmez.Local.Good
