import ColmezArithmetic.GoodFrame
import ColmezArithmetic.FixedOriginal

/-!
# Both local geometric reductions at the representative interface
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open MvPowerSeries

variable {I m n : Type} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m] [Fintype n]
    (e : I ≃ InfinitePlace s.L)

namespace PrimitiveFrame

variable {s M B p ι e} {u : Local.Lists I n m (valRingCp p.val)}
    (R : s.PrimitiveFrame M B p ι e u)

/-- The translated cells are given by the actual prime-to-p theta
and rigidified square identities at the rescaled coordinates. -/
def ThetaExpansion (f : MvPowerSeries (Local.Variables I m) ℂ_[p.val]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries (Local.Variables I m) ℂ_[p.val])
    (w : Fin k → valRingCp p.val), f = ∑ j, C (w j : ℂ_[p.val]) * ∏ c, V j c ∧
    ∀ j c, Local.ThetaCell (R.U c) (V j c)

end PrimitiveFrame

variable (L : Local.Family I p.val)

/-- The primary geometric input here is a primitive factorization
with the two scalar cube identities and actual Rosati adjunction. -/
def PrimitiveData : Prop :=
  ∃ t : I → ℂ_[p.val], (∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) ∧
    ∀ u : Local.Lists I L.n L.m (valRingCp p.val), ∃ R : s.PrimitiveFrame M B p ι e u,
      ∀ j, R.ThetaExpansion (Local.pullback (Local.scaled t u) (L.F j))

theorem goodFrame_of_primitive (hp : ¬p.val ∣ a.Q) (h : s.PrimitiveData M B p ι e L) :
    s.GoodFrame M B p ι e L hp := by
  intro hs
  obtain ⟨t,ht,hu⟩ := h
  refine ⟨t,ht,fun u => ?_⟩
  obtain ⟨R,hR⟩ := hu u
  exact ⟨R.toFrame hp hs,fun j => (R.toFrame hp hs).translated_of_theta (hR j)⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def PrimitiveLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedGeometry M B p ι e (d.L r)) ∧
    (¬p.val ∣ a.Q → (∀ r, s.OrdinaryData M B p ι e (d.L r)) ∧
      (p.val ≤ Y x → ∀ r, s.PrimitiveData M B p ι e (d.L r)))

theorem geometricLocalExpansion_of_primitive (h : s.PrimitiveLocalExpansion M B p ι l D₀ z) :
    s.GeometricLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hd,hg⟩ := h
  exact ⟨d,e,hq,hd,fun hp => ⟨(hg hp).1, fun hY r =>
    s.goodFrame_of_primitive M B p ι e (d.L r) hp ((hg hp).2 hY r)⟩⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def PrimitiveRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.PrimitiveLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem geometricRepresentatives_of_primitive (h : s.PrimitiveRepresentatives M B l D₀ T₀ V σ₀) :
    s.GeometricRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  exact ⟨U, hU, fun ρ hρ i j =>
    s.geometricLocalExpansion_of_primitive M B p ρ l D₀ (hu ρ hρ i j)⟩

end Colmez.ChosenBottom.Stage
