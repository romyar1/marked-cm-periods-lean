import ColmezArithmetic.MeasuredAxis

/-!
# Local denominator of a class dual to the marked coordinate

Write D = I J where I is the denominator of the coordinate
differential and D is the full axis ideal. The dual vector in a
local frame has reciprocal coordinate. Its denominator, tested at
every prime of the model field, is exactly J.
-/

noncomputable section
open NumberField New.Colmez
open scoped Classical
namespace Colmez.Measured
variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Fintype ι] [DecidableEq ι] {e : ι → E →ₐ[ℚ] L}
    {M : Submodule (𝓞 L) (ι → L)}
    {P D J : Ideal (𝓞 L)} (F : LocalFrame e M P)

theorem opposite_local (hp : P.IsPrime) (he : Function.Injective e) (hM : CyclicFrame e M) (hfg : M.FG)
    (i : ι) (hd : D = differentialDenom M i * J) (a : 𝓞 L) :
    (∃ s : 𝓞 L, s ∉ P ∧ ∃ y ∈ D, (y : L) = (s : L) * (a : L) * (F.m i)⁻¹) ↔
      ∃ s : 𝓞 L, s ∉ P ∧ s * a ∈ J := by
  let I := differentialDenom M i
  have hn : I ≠ 0 := by
    rw [show I = _ from differential_eq he hM hfg i]
    exact eigenProd_ne_bot (family_injective he) i
  constructor
  · rintro ⟨s,hs,y,hy,hye⟩
    refine ⟨s,hs,?_⟩
    rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,← mul_dvd_mul_iff_left hn,
      Ideal.dvd_iff_le,← hd,Ideal.mul_le]
    intro b hb c hc
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hc
    obtain ⟨u,hu⟩ := hb F.m F.mem
    have eq : b * (s * a * r) = (u * r) * y := by
      apply RingOfIntegers.coe_injective
      change (b : L) * ((s : L) * a * r) = algebraMap (𝓞 L) L u * (r : L) * (y : L)
      rw [hu,hye]
      have hz := F.nonzero hM i
      field_simp
    rw [eq]
    exact Ideal.mul_mem_left _ _ hy
  · rintro ⟨s,hs,hsj⟩
    obtain ⟨d,hd',hdi⟩ := F.inverse he hM i
    rw [← differential_eq he hM hfg] at hd'
    refine ⟨F.s * s,hp.mul_notMem F.unit hs,d * (s * a),hd.symm ▸ Ideal.mul_mem_mul hd' hsj,?_⟩
    change (d : L) * ((s : L) * a) = (F.s : L) * (s : L) * a * (F.m i)⁻¹
    rw [← hdi]
    have hz := F.nonzero hM i
    field_simp

end Colmez.Measured
