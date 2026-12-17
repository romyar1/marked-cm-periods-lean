import ColmezArithmetic.SeparationSeedTheta

/-!
# Theta coordinates from a local analytic frame

A generated presentation of the pulled line suffices. Trivialize
on an overlap and multiply the regular coordinate ratios by the
local analytic factor. The transition law makes the result
independent of both charts. The construction follows the frame
arguments in Axiom Math, c578e9b1, Apache 2.0, in
`New/Derivatives/Vacuum/TraceOneThetaLine.lean` and
`New/Derivatives/Vacuum/MarkedProjectiveReadings.lean`.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter Topology
open scoped Classical
namespace Colmez.Vacuum
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I J : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {N : LineBundle X I} {M : LineBundle X J}

structure AnalyticFrame (p : V → (Spec (of ℂ) ⟶ X)) (M : LineBundle X J) where
  value : V → J → ℂ
  nonzero : ∀ z j, LandsIn (p z) (M.opens j) → value z j ≠ 0
  analytic : ∀ z j, LandsIn (p z) (M.opens j) → AnalyticAt ℂ (value · j) z
  transition : ∀ z i j, LandsIn (p z) (M.opens i) → LandsIn (p z) (M.opens j) →
    value z i * M.transition i j (of ℂ) (p z) = value z j

namespace AnalyticFrame
variable {Λ : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ} (F : AnalyticFrame p M)

def Multiplier (Λ : Submodule ℤ V) (B : RealComplexForm V) (χ : V → ℂ) : Prop :=
  ∀ l ∈ Λ, ∀ z j, LandsIn (p z) (M.opens j) →
    F.value (z + l) j = χ l * Complex.exp (B l z + B l l / 2) * F.value z j

set_option maxHeartbeats 1150000 in
theorem coordinates (hol : ∀ z, HolomorphicAt p z) (lin : N.IsLinearSystem)
    {u : I × J → PointFn X} (hu : (N.mul M.inv).IsFrame u)
    (hχ : IsAppellHumbert (L := Λ) B χ) (per : ∀ l ∈ Λ, ∀ z, p (z + l) = p z)
    (aut : F.Multiplier Λ B χ) :
    ∃ θ : V → I → ℂ, Nonempty (HasThetaCoords Λ p N B χ θ) ∧
      ∀ z i j, LandsIn (p z) (N.opens i) → LandsIn (p z) (M.opens j) →
        θ z i * u (i,j) (of ℂ) (p z) = F.value z j := by
  choose a ha using fun x : Spec (of ℂ) ⟶ X => N.exists_landsIn x
  choose b hb using fun x : Spec (of ℂ) ⟶ X => M.exists_landsIn x
  let θ (z : V) (k : I) := F.value z (b (p z)) / u (a (p z),b (p z)) (of ℂ) (p z) *
    N.transition (a (p z)) k (of ℂ) (p z)
  have hn z i j (hi : LandsIn (p z) (N.opens i)) (hj : LandsIn (p z) (M.opens j)) :
      u (i,j) (of ℂ) (p z) ≠ 0 := (hu.2 _ _ _ (landsIn_inf.mpr ⟨hi,hj⟩)).ne_zero
  have eqn z i j k (hi : LandsIn (p z) (N.opens i)) (hj : LandsIn (p z) (M.opens j)) :
      θ z k = F.value z j / u (i,j) (of ℂ) (p z) * N.transition i k (of ℂ) (p z) := by
    let r := a (p z)
    let s := b (p z)
    have he : u (r,s) (of ℂ) (p z) = (N.transition r i _ (p z) * M.transition j s _ (p z)) *
        u (i,j) _ (p z) :=
      hu.1.2 (r,s) (i,j) _ _ (landsIn_inf.mpr ⟨ha _,hb _⟩) (landsIn_inf.mpr ⟨hi,hj⟩)
    change F.value z s / u (r,s) _ (p z) * N.transition r k _ (p z) = _
    have ht : N.transition r k _ (p z) = N.transition r i _ (p z) * N.transition i k _ (p z) :=
      (lin.isSection k).2 r i _ _ (ha _) hi
    rw [he,← F.transition z j s hj (hb _),ht]
    have hn₁ := (N.isUnit_transition (ha _) hi).ne_zero
    have hn₂ := (M.isUnit_transition hj (hb _)).ne_zero
    have hn₃ := hn z i j hi hj
    dsimp only [r,s]
    field_simp
  refine ⟨θ,⟨⟨lin,hχ,fun k => ⟨fun z => ?_,?_⟩,fun z => ?_⟩⟩,?_⟩
  · let i := a (p z)
    let j := b (p z)
    obtain ⟨h₀,h₁⟩ := hol z (hu.1.1 (i,j)) (landsIn_inf.mpr ⟨ha _,hb _⟩)
    have h₂ := (hol z (lin.isRegularOn_transition i k) (ha _)).2
    apply (((F.analytic z j (hb _)).div h₁ (hn z i j (ha _) (hb _))).mul h₂).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with w hw
    exact eqn w i j k (landsIn_inf.mp hw).1 (landsIn_inf.mp hw).2
  · intro l hl z
    simp only [θ,per l hl z,aut l hl z _ (hb _),mul_div_assoc,mul_assoc]
  · exact (lin.isHomogeneousCoords_transition (ha (p z))).smul
      (div_ne_zero (F.nonzero z _ (hb _)) (hn z _ _ (ha _) (hb _))).isUnit
  · intro z i j hi hj
    rw [eqn z i j i hi hj,N.transition_self i _ _ hi,mul_one,div_mul_cancel₀ _ (hn z i j hi hj)]

end AnalyticFrame
end Colmez.Vacuum
