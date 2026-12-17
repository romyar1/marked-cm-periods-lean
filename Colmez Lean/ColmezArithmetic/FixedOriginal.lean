import ColmezArithmetic.FixedGeometry
import ColmezArithmetic.FixedRadii
import ColmezArithmetic.FixedColumns

/-!
# Original-disc input to the representative theorem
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

open Local.Fixed MvPowerSeries

local notation "Freal" => maximalRealSubfield a.F

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

omit [Fintype I] [DecidableEq I] [IsGalois ℚ K] in
theorem exists_Cartier_scales :
    ∃ r : I → ℂ_[p.val], ∀ i, ‖r i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i)) := by
  have h (i : I) : ∃ r : ℂ_[p.val], ‖r‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i)) :=
    exists_radius_scale (s.localType M) (s.label M (e i)) p (s.restricted M B p ι)
  choose r hr using h
  exact ⟨r,hr⟩

/-- The theta comparisons on the original discs, for arbitrary
choices of the scaling elements with the prescribed norms. -/
def OnCartierDisc : Prop :=
  ∀ r : I → ℂ_[p.val], (∀ i, ‖r i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) →
    ∀ j, s.FixedSections M B p ι (fun v : I × L.m × L.n => s.bottomBlock (e v.1))
      (rescale (fun v => r v.1) (L.F j))

omit [DecidableEq I] [IsGalois ℚ K] in
theorem fixedGeometry_of_Cartier (h : s.OnCartierDisc M B p ι e L) :
    s.FixedGeometry M B p ι e L := by
  obtain ⟨r,hr⟩ := s.exists_Cartier_scales M B p ι e
  exact ⟨r,hr,h r hr⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def GeometricLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedGeometry M B p ι e (d.L r)) ∧
    (∀ hp : ¬p.val ∣ a.Q, (∀ r, s.OrdinaryData M B p ι e (d.L r)) ∧
      (p.val ≤ Y x → ∀ r, s.GoodFrame M B p ι e (d.L r) hp))

theorem framedLocalExpansion_of_geometry
    (hc : p.val ∣ a.Q → cost Freal p.val ≤ D₀.c p.val)
    (h : s.GeometricLocalExpansion M B p ι l D₀ z) :
    s.FramedLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hd,hg⟩ := h
  exact ⟨d,e,hq,fun hp r => s.fixedData_of_geometry M B p ι e (d.L r) D₀ hp (hc hp) (hd hp r),hg⟩

open scoped Matrix
variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def GeometricRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.GeometricLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem framedRepresentatives_of_geometry
    (hc : ∀ p : Nat.Primes, p.val ∣ a.Q → cost Freal p.val ≤ D₀.c p.val)
    (h : s.GeometricRepresentatives M B l D₀ T₀ V σ₀) :
    s.FramedRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  exact ⟨U, hU, fun ρ hρ i j =>
    s.framedLocalExpansion_of_geometry M B p ρ l D₀ (hc p) (hu ρ hρ i j)⟩

theorem localRepresentatives_of_geometry
    (hc : ∀ p : Nat.Primes, p.val ∣ a.Q → cost Freal p.val ≤ D₀.c p.val)
    (h : s.GeometricRepresentatives M B l D₀ T₀ V σ₀) :
    s.LocalRepresentatives M B l D₀ T₀ V σ₀ :=
  s.localRepresentatives_of_framed M B l D₀ T₀ V σ₀
    (s.framedRepresentatives_of_geometry M B l D₀ T₀ V σ₀ hc h)

end Colmez.ChosenBottom.Stage
