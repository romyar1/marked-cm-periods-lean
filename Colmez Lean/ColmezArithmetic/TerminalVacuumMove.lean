import ColmezArithmetic.TerminalLocalShift

/-!
# Stability under pairs of finite adelic moves

The lattice change and the two determinant characters act by units
at the prime of the reading. Adapted from Axiom Math, revision
c578e9b1, Apache 2.0, New/Derivatives/Vacuum/JetIntegrality.lean,
lines 292–324 and New/UpperBound/Kernels/ThetaLiftGauge.lean,
lines 1350–1374.
-/
noncomputable section
open New New.Space New.WeilData New.G Matrix NumberField Submodule Complex
open scoped Classical ComplexConjugate
namespace Colmez.Terminal
variable {E n : Type} [Field E] [CMType E] [WeilData E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {d : 𝔸f E} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε) (c : ℂ)

theorem vacuum_move {g : Gf E n} (hg : g ∈ integralAbove n p) (hd : d ∈ Ô E) :
    V.ω (1,g) (c • V.vacElem) ∈ shifts (p := p) V c d := by
  have he : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv,← mul_conj',div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  have hu : ‖ιₚ (finMultiplier g⁻¹)⁻¹‖ = 1 := by
    simp [Parameters.norm_finMultiplier_eq_one (inv_mem hg)]
  rw [map_smul (V.ω (1,g)),omega_vacElem_sum,he,smul_comm c]
  refine shift_smul V c hu.le ?_
  rw [smul_finsum]
  refine finsum_induction (· ∈ shifts (p := p) V c d) (zero_mem _)
    (fun _ _ => add_mem) fun y => ?_
  rw [← map_smul]
  exact shift_mem V c (local_move hg (lattice_le_local hd y.out.property))

theorem omega_shift {g : Gf E n} (hg : g ∈ integralAbove n p) (hd : d ∈ Ô E)
    {x : n → 𝔸f E} (hx : x ∈ localPeriods n p d) :
    V.ω (1,g) (V.finHeisenbergOp x (c • V.vacElem)) ∈ shifts (p := p) V c d := by
  rw [omega_finHeisenbergOp]
  exact shift_add V c (local_move hg hx) (vacuum_move V c hg hd)

variable {m : Type} [Fintype m] [DecidableEq m]
    {a b : AutChar E} {ea eb : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
local notation "V₀" => Space.hom (stdSpace E n) (stdSpace E m)

set_option maxHeartbeats 800000 in
theorem pair_shift (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    {g : Gf E n} {h : Gf E m} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove m p)
    (hd : d ∈ Ô E) {x : m × n → 𝔸f E} (hx : x ∈ localPeriods (m × n) p d) :
    pairWeil (stdSpace E n) (stdSpace E m) a b ((1,g),1,h)
      ((V₀).finHeisenbergOp x (c • (V₀).vacElem)) ∈ shifts (p := p) V₀ c d := by
  have hχ : ‖ιₚ (pairChar a b (((1,g),1,h) : G E (1 : n → ℤˣ) × G E 1))‖ ≤ 1 := by
    simp [ha.norm_apply_detFin_eq_one hh,hb.norm_apply_detFin_eq_one hg]
  have hi : (onHom (((1,g),1,h) : G E (1 : n → ℤˣ) × G E (1 : m → ℤˣ))).2 ∈
      integralAbove (m × n) p :=
    fun w hw => onHom_atPlace_mem (hg w hw) (hh w hw)
  apply shift_smul V₀ c hχ
  rw [onHom_fin g h]
  exact omega_shift V₀ c hi hd hx

end Colmez.Terminal
