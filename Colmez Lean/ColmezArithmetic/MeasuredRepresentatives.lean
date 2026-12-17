import ColmezArithmetic.MeasuredEvaluation
import ColmezArithmetic.MeasuredDifferential

/-!
# Nonzero integral representatives on every paired local chart

The two nonzero factors of the different axis provide an integral
differential and an integral multiple of its opposite. Transporting
the latter by the local change of frame preserves nonvanishing.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical nonZeroDivisors
namespace Colmez
namespace Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι] [Fintype ι]
    {M : Submodule (𝓞 L) (ι → L)} {P : Ideal (𝓞 L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (F : LocalFrame (fun j => φ.comp (τ j)) M P)

theorem axis_representatives (hp : P.IsMaximal) (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    ∃ (a b : L) (ξ : Dual (𝓞 L) M) (r : DeRhamFiber E (𝓞 L)),
      a ≠ 0 ∧ b ≠ 0 ∧ (∀ v, (ξ v : L) = a * v.val i) ∧
      ∀ ρ, (tensorValues E φ r ρ : L) = b * opposite τ F.m i ρ := by
  have hn := full_ne_zero φ (τ i)
  rw [← dual_mul_opposite τ φ hτ hM hfg] at hn
  obtain ⟨a,ha,hna⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (left_ne_zero_of_mul hn)
  obtain ⟨b,hb,hnb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (right_ne_zero_of_mul hn)
  obtain ⟨ξ,hξ⟩ := (integral_coordinate τ φ hM hfg i a).mp
    (FractionalIdeal.mem_coeIdeal_of_mem _ ha)
  have h := (opposite_fractional τ φ hM hfg hτ i b).mp
    (FractionalIdeal.mem_coeIdeal_of_mem _ hb) P hp F
  obtain ⟨s,hs,r,hr⟩ := (integralAt_tensor φ P _).mp h
  have nz (x : 𝓞 L) (hx : x ≠ 0) : (x : L) ≠ 0 := fun h =>
    hx (RingOfIntegers.coe_injective h)
  refine ⟨a,(s : L) * b,ξ,r,nz a hna,mul_ne_zero (nz s (fun he => hs (he ▸ P.zero_mem)))
    (nz b hnb),hξ,fun ρ => ?_⟩
  rw [hr,Pi.smul_apply,smul_eq_mul,mul_assoc]

end Measured
namespace CMModel.LocalLines
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {A : CMModel η S}
    {P : Ideal (𝓞 A.L)} (l : A.LocalLines P)

theorem first_representatives (hp : P.IsMaximal) (i : Fin A.n) :
    ∃ (a b : A.L) (ξ : Dual (𝓞 A.L) A.C.lattice) (r : DeRhamFiber E (𝓞 A.L)),
      (∀ v, (ξ v : A.L) = a * v.val i) ∧
      (∀ ρ, (tensorValues E A.φ r ρ : A.L) = b * opposite A.τ l.F.m i ρ) ∧
      (l.first ξ r : A.L) = a * b ∧ a * b ≠ 0 := by
  obtain ⟨a,b,ξ,r,ha,hb,hξ,hr⟩ :=
    axis_representatives A.τ A.φ l.F hp A.distinct A.frame A.C.fg i
  exact ⟨a,b,ξ,r,hξ,hr,(l.first_pair i i a b ξ hξ r hr).trans (ite_eq_left rfl),mul_ne_zero ha hb⟩

theorem second_representatives (hp : P.IsMaximal) (i : Fin A.n) :
    ∃ (a b : A.L) (ξ : Dual (𝓞 A.L) A.D.lattice) (u : Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L))),
      (∀ v, (ξ v : A.L) = a * v.val i) ∧
      (∀ ρ, (u (l.change.T (LocalChange.entry A.φ ρ)) : A.L) =
        b * opposite A.transposeLabels l.G.m i ρ) ∧
      (u (l.second ξ) : A.L) = a * b ∧ a * b ≠ 0 := by
  obtain ⟨a,b,ξ,r,ha,hb,hξ,hr⟩ := axis_representatives A.transposeLabels A.φ l.G hp
    (dualLabel_involution.injective.comp A.distinct) A.transpose_frame A.D.fg i
  let u := l.change.carry r
  let d := (l.change.d : A.L)
  have hd : d ≠ 0 := fun h => l.change.unit ((show l.change.d = 0 from
    RingOfIntegers.coe_injective h) ▸ P.zero_mem)
  have hu (ρ) : (u (l.change.T (LocalChange.entry A.φ ρ)) : A.L) =
      d * b * opposite A.transposeLabels l.G.m i ρ := by
    dsimp only [u]
    rw [l.change.carry_pair]
    change d * (tensorValues E A.φ r ρ : A.L) = _
    rw [hr,mul_assoc]
  exact ⟨a,d * b,ξ,u,hξ,hu,(l.second_pair i i a (d*b) ξ hξ u hu).trans (ite_eq_left rfl),
    mul_ne_zero ha (mul_ne_zero hd hb)⟩

end CMModel.LocalLines
end Colmez
