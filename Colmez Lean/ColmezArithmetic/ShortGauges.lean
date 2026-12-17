import ColmezArithmetic.ShortBasis
import ColmezArithmetic.ArchExpansion
import Colmez.TraceKernel

/-!
# Gauge on the full source level

For each complex automorphism the supremum of the tensor norms is
a maximum on the finite set of classes. Right translation by an
integral element preserves both the finite lattices and these bounds.
-/

noncomputable section
open New New.Space New.Rows NumberField Matrix
open scoped Classical
namespace Colmez.Short

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K]

abbrev Level (K : Subgroup (Gf E n)) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) := levelSpace (algFormRep κ e) K

omit [IsLevel K] in
def atPoint (σ : ℂ ≃+* ℂ) (φ : Level K κ e) (g : Gf E n) : ℝ :=
  ‖Arch.tensorMap n κ (σ ∘ φ.val.val g)‖

omit [IsLevel K] in
theorem atPoint_sq (σ : ℂ ≃+* ℂ) (φ : Level K κ e) (g : Gf E n) :
    atPoint σ φ g ^ 2 = weylNormSq (σ ∘ φ.val.val g) :=
  Arch.tensor_norm_sq _

theorem bounded (σ : ℂ ≃+* ℂ) (φ : Level K κ e) :
    BddAbove (Set.range (atPoint σ φ)) := by
  refine (Set.finite_range (fun c : StdClasses K => atPoint σ φ c.out)).bddAbove.mono ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul (stdSpace E n).embFin K Quot.out_eq g
  refine ⟨c, ?_⟩
  have he : weylNormSq (σ ∘ (stdSpace E n).weightRep κ e γ (φ.val.val c.out)) =
      weylNormSq (σ ∘ φ.val.val c.out) := by
    simpa [weylNormSq, gramForm_apply] using
      congrArg Complex.re (gramForm_map_weightRep (e := e) (σ : ℂ →+* ℂ) γ
        (φ.val.val c.out) (φ.val.val c.out))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Arch.tensor_norm_sq, Arch.tensor_norm_sq, levelSpace_smoothFormRep_apply φ.property,
    MonoidHom.one_apply, one_smul]
  exact he.symm

def high (σ : ℂ ≃+* ℂ) (φ : Level K κ e) : ℝ := ⨆ g, atPoint σ φ g

theorem atPoint_le (σ : ℂ ≃+* ℂ) (φ : Level K κ e) (g : Gf E n) :
    atPoint σ φ g ≤ high σ φ := le_ciSup (bounded σ φ) g

theorem high_sub (σ : ℂ ≃+* ℂ) (φ ψ : Level K κ e) :
    high σ (φ - ψ) ≤ high σ φ + high σ ψ := by
  apply ciSup_le
  intro g
  refine le_trans ?_ (add_le_add (atPoint_le σ φ g) (atPoint_le σ ψ g))
  have he : σ ∘ (φ - ψ).val.val g = (σ ∘ φ.val.val g) - (σ ∘ ψ.val.val g) :=
    funext fun _ => map_sub σ _ _
  unfold atPoint
  rw [he, map_sub]
  exact norm_sub_le ..

def finiteBall (K : Subgroup (Gf E n)) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) : AddSubgroup (Level K κ e) where
  carrier := {φ | ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    φ.val ∈ integralFormsAt (p := p) ⊤ 1}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' h h' := fun p _ _ => Submodule.add_mem _ (h p) (h' p)
  neg_mem' h := fun p _ _ => Submodule.neg_mem _ (h p)

def gauges (K : Subgroup (Gf E n)) [IsLevel K] (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) : TraceKernel.Gauges (Level K κ e) (ℂ ≃+* ℂ) where
  integral := finiteBall K κ e
  size := high
  nonneg σ φ := (norm_nonneg _).trans (atPoint_le σ φ 1)
  sub_le := high_sub

theorem short_iff (φ : Level K κ e) (B : ℝ) :
    φ ∈ (gauges K κ e).short B ↔ IsShort B φ.val := by
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨fun p _ _ => (Submodule.mem_inf.mp (hi p)).2, fun σ g => ?_⟩
    rw [← atPoint_sq]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (atPoint_le σ φ g) 2) (h σ)
  · rintro ⟨hi, h⟩
    refine ⟨fun p _ _ => Submodule.mem_inf.mpr ⟨Submodule.mem_top, hi p⟩, fun σ => ?_⟩
    have hb := (weylNormSq_nonneg _).trans (h σ 1)
    apply (Real.le_sqrt ((gauges K κ e).nonneg σ φ) hb).mp
    apply ciSup_le
    intro g
    exact (Real.le_sqrt (norm_nonneg _) hb).mpr ((atPoint_sq σ φ g).trans_le (h σ g))

theorem preserves {k : Gf E n} (hk : k ∈ stdLevel E n)
    (U : Module.End ℂ (Level K κ e))
    (hU : ∀ φ, (U φ).val = algFormRep κ e k φ.val) : (gauges K κ e).preserves U := by
  constructor
  · intro φ h p _ _
    have hi : GaugeLe (p := p) 1 1 φ.val := (Submodule.mem_inf.mp (h p)).2
    rw [hU]
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_top, ?_⟩
    intro g
    simpa [weylGauge_mul_of_mem_integralAbove, stdLevel_le_localLevel hk] using hi (g * k)
  · intro σ φ
    apply ciSup_le
    intro g
    unfold atPoint
    rw [hU]
    exact atPoint_le σ φ (g * k)

end Colmez.Short
