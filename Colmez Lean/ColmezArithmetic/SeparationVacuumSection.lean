import ColmezArithmetic.SeparationVacuumHaar
import ColmezArithmetic.HodgeCharts
import Lib.CM.Colmez.HodgeDualIsogeny
import Colmez.ArchRows

/-!
# An integral section and its primitive complex coefficient

We use the module of global sections of a line bundle on the given
scheme. A nonzero reading on every closed fibre forces a primitive
generator of the direct image. At each embedding the signed theta
condition cuts out the one-dimensional analytic vacuum space.
-/

noncomputable section
open New New.Space New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open Real
open scoped Classical
namespace Colmez.Vacuum
variable {L : Type} [Field L] {X : Over (Spec (of (𝓞 L)))}

/-- An integral line, a basis for its global sections after
principalization and a section surviving on each closed fibre. -/
structure IntegralSection (X : Over (Spec (of (𝓞 L)))) where
  I : Type
  bundle : LineBundle X.left I
  basis : Module.Basis Unit (𝓞 L) (bundle.H0 (𝓞 L))
  S : bundle.H0 (𝓞 L)
  survives : ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∃ (A : CommRingCat) (p : Spec A ⟶ X.left) (i : I),
      (∀ r ∈ P, (Spec.preimage (p ≫ X.hom)).hom r = 0) ∧ S.val i A p ≠ 0

namespace IntegralSection
variable (H : IntegralSection X)

theorem unit_multiple : ∃ u : (𝓞 L)ˣ, H.S = (u : 𝓞 L) • H.basis () := by
  let a := H.basis.repr H.S ()
  have ha : a • H.basis () = H.S := by simpa [a] using H.basis.sum_repr H.S
  have hu : IsUnit a := by
    apply Ideal.span_singleton_eq_top.mp
    by_contra h
    obtain ⟨P,hP,hmem⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨A,p,i,hp,hi⟩ := H.survives P hP
    rw [← ha] at hi
    change (Spec.preimage (p ≫ X.hom)).hom a * (H.basis ()).val i A p ≠ 0 at hi
    exact hi (by rw [hp a (hmem (Ideal.subset_span (Set.mem_singleton a))), zero_mul])
  exact ⟨hu.unit, ha.symm⟩

variable [AddObj X]

/-- Complex points and frame coordinates of the line on the actual
period torus. The parameterization has precisely the Weil period lattice. -/
structure Chart (σ : L →+* ℂ) (E : Type) [Field E] [CMType E] [WeilData E] where
  e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ X)
  onto : Function.Surjective e
  kernel : ∀ z, e z = 0 ↔ z ∈ realLattice E Unit
  index : (InfinitePlace E × Unit → ℂ) → H.I
  inside : ∀ z, LandsIn (e z).left (H.bundle.opens (index z))
  frame : (InfinitePlace E × Unit → ℂ) → ℂˣ

namespace Chart
variable {H} {σ : L →+* ℂ} {E : Type} [Field E] [CMType E] [WeilData E] (C : H.Chart σ E)

def read (s : H.bundle.H0 (𝓞 L)) (z : InfinitePlace E × Unit → ℂ) : ℂ :=
  (C.frame z).val * s.val (C.index z) (of ℂ) (C.e z).left

theorem read_smul (r : 𝓞 L) (s : H.bundle.H0 (𝓞 L)) :
    C.read (r • s) = σ (r : L) • C.read s := by
  funext z
  change (C.frame z).val * ((Spec.preimage ((C.e z).left ≫ X.hom)).hom r *
    s.val (C.index z) _ (C.e z).left) = σ (r : L) * C.read s z
  have he : (C.e z).left ≫ X.hom = Spec.map (ofHom (σ.comp (algebraMap (𝓞 L) L))) := Over.w (C.e z)
  rw [he, Spec.preimage_map]
  change (C.frame z).val * (σ (r : L) * s.val (C.index z) _ (C.e z).left) = _
  exact mul_left_comm _ _ _

def Signed : Prop := IsThetaFunction (idealLattice E Unit) (C.read H.S) ∧ C.read H.S ≠ 0

theorem exists_coeff (hs : C.Signed) : ∃ c : ℂ, c ≠ 0 ∧ C.read H.S = sectionFn E c := by
  obtain ⟨c,hc⟩ := (stdSpace E Unit).isThetaFunction_iff.mp hs.1
  refine ⟨c, fun h => hs.2 ?_, ?_⟩
  · rw [← hc, h, zero_smul]
  · rw [sectionFn, ← entireThetaHom_apply, map_smul, entireThetaHom_apply, hc]

def frameLog : ℝ := log (√(torusNormSq E (C.read (H.basis ()))))

theorem frame_eq {u : (𝓞 L)ˣ} (hu : H.S = (u : 𝓞 L) • H.basis ())
    {c : ℂ} (hc : c ≠ 0) (he : C.read H.S = sectionFn E c) :
    log ‖c‖ = log ‖σ ((u : 𝓞 L) : L)‖ + C.frameLog := by
  let a := σ ((u : 𝓞 L) : L)
  have ha : a ≠ 0 := (map_ne_zero σ).mpr (fun h => u.ne_zero (RingOfIntegers.ext h))
  have hb : C.read (H.basis ()) = sectionFn E (a⁻¹ * c) := by
    rw [hu, C.read_smul] at he
    have h := congrArg (a⁻¹ • ·) he
    rw [show σ ((u : 𝓞 L) : L) = a from rfl, inv_smul_smul₀ ha] at h
    rw [h, sectionFn, sectionFn, ← entireThetaHom_apply, ← entireThetaHom_apply,
      ← map_smul, smul_smul]
  rw [frameLog, hb, log_torus_norm, norm_mul, norm_inv,
    log_mul (inv_ne_zero (norm_ne_zero_iff.mpr ha)) (norm_ne_zero_iff.mpr hc), log_inv]
  unfold a
  ring

end Chart

variable [NumberField L]

theorem mean_coeff (c : (L →+* ℂ) → ℂ) (b : (L →+* ℂ) → ℝ)
    (hc : ∀ σ, c σ ≠ 0)
    (he : ∀ σ, ∃ (E : Type) (_ : Field E) (_ : CMType E) (_ : WeilData E) (C : H.Chart σ E),
      C.read H.S = sectionFn E (c σ) ∧ C.frameLog = b σ) :
    Arch.mean (fun σ => log ‖c σ‖) = Arch.mean b := by
  obtain ⟨u,hu⟩ := H.unit_multiple
  have hunit : |(Algebra.norm ℚ ((u : 𝓞 L) : L) : ℝ)| = 1 := by
    rw [← Algebra.coe_norm_int]
    rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  have hsum := sum_log_norm_embeddings ((u : 𝓞 L) : L)
    (fun h => u.ne_zero (RingOfIntegers.ext h))
  rw [hunit, log_one] at hsum
  have hlog (σ : L →+* ℂ) : log ‖c σ‖ = log ‖σ ((u : 𝓞 L) : L)‖ + b σ := by
    obtain ⟨E,_,_,_,C,hC,hb⟩ := he σ
    rw [← hb]
    exact C.frame_eq hu (hc σ) hC
  simp only [hlog, Arch.mean,
    Finset.sum_add_distrib, hsum, zero_add]

end IntegralSection
end Colmez.Vacuum
