import ColmezArithmetic.SeesawLinear
import ColmezArithmetic.SeesawLattices
import Colmez.TraceKernel

/-!
# Vanishing from invariance of the restricted coefficients

The local calculation needs only show invariance under a single
residue translation on the definite subgroup. Subtraction commutes
with every quotient integral. The cyclic trace identity converts the
simultaneous trace condition into the required difference of translates.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw
open Colmez.TraceKernel
namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (P : Finset (FinPlace E)) (T : FinPlace E → Module.End ℂ U)
    (src : U → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)

def AnalyticRow.SplitInvariant : Prop :=
  ∀ (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i)) (k : ℕ) (hk : k+1 ≤ R.len),
    Odd (R.len - (k+1)) → ∀ w ∈ P,
    ∀ (g : G E (1 : (R.X (k+1) ⊕ Unit) → ℤˣ)) (a : GInf E (R.signs (k+1)))
      (x : Gf E (R.Y (k+1))), (R.grading (k+1) hk).LatticeSplitsAt w x → ∀ φ,
      let Y := R.grading (k+1) hk
      (withSource R (src φ)).unfoldStage ξ y k (Nat.le_of_succ_le hk) Y (Y.inclX g * (a,x)) =
        (withSource R (src (T w φ))).unfoldStage ξ y k (Nat.le_of_succ_le hk) Y (Y.inclX g * (a,x))

theorem trace_vanishes {n : ℕ} (hn : 0 < n) (ht : ∀ w ∈ P, T w ^ n = 1)
    (hw : ∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (hsub : ∀ φ ψ, src (φ-ψ) = src φ - src ψ) (hi : R.SplitInvariant P T src)
    {φ : U} (hφ : φ ∈ source n T P) : (withSource R (src φ)).VanishesAtSplit P := by
  intro ξ y k hk ho w hm γ a x hsp
  let S := withSource R (src φ)
  let Y := R.grading (k+1) hk
  let W := fun δ : Y.besselGroup ↦ S.unfoldStage ξ y k (Nat.le_of_succ_le hk) Y (δ.val * (a,x))
  have hw' : Y.IsEquivariant W := isEquivariant_unfoldStep
    (row_equivariant S ξ y (hw φ) k (Nat.le_of_succ_le hk)) (R.genericConst_eq k hk) (a,x)
  refine vanish_of_levi Y ho hw' ?_ γ
  intro g
  have hd : φ ∈ (⊤ : Submodule ℂ U).map (1 - T w) := by
    rw [map_difference (Nat.cast_ne_zero.mpr hn.ne') (ht w hm) ⊤ (fun _ _ ↦ Submodule.mem_top)]
    exact ⟨Submodule.mem_top, mem_source.mp hφ w hm⟩
  obtain ⟨ψ,_,he⟩ := hd
  change ψ - T w ψ = φ at he
  change (withSource R (src φ)).unfoldStage ξ y k (Nat.le_of_succ_le hk) Y (Y.inclX g * (a,x)) = 0
  rw [← he, hsub, row_sub_at R ξ y (hw ψ) (hw (T w ψ)) k hk, sub_eq_zero]
  exact hi ξ y k hk ho w hm g a x hsp ψ

end Colmez.Seesaw
