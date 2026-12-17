import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.Adelic.Hecke.ClassSums
import Lib.Weil.DualPair.FiniteAction

/-!
# Translation by an integral central scalar at a free level

Adapted from Axiom Math, `New/UpperBound/Size/ShortColumns.lean`,
lines 563–575, 647–656 and 956–1029 at revision c578e9b1,
under Apache 2.0. See `third_party/erh-totally-real` for the
license and attribution. The present statement takes arbitrary
levels and an order modulo the smaller level, without its upstream
application-specific data.
-/

noncomputable section

open New New.Space NumberField Module Subgroup Submodule

namespace Colmez.RankScalar

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (K : Subgroup (Gf E n))

/-- Central right translation, restricted to the specified level. -/
def action : Representation ℂ (unitary (𝔸f E)) (levelSpace (algFormRep κ e) K) :=
  Representation.subrepresentation ((algFormRep κ e).comp (scalarFin n)) _
    fun _ _ h ↦ map_mem_levelSpace_of_commute h fun k ↦
      (New.Seesaw.commute_scalarFin k.val).symm.map (algFormRep κ e)

abbrev operator (z : unitary (𝔸f E)) : Module.End ℂ (levelSpace (algFormRep κ e) K) :=
  action κ e K z

theorem action_val (z : unitary (𝔸f E)) (f : levelSpace (algFormRep κ e) K) :
    (action κ e K z f).val = algFormRep κ e (scalarFin n z) f.val := rfl

theorem action_commute (z y : unitary (𝔸f E)) : Commute (action κ e K z) (action κ e K y) :=
  (Commute.all z y).map (action κ e K)

theorem action_pow (z : unitary (𝔸f E)) {d : ℕ} (hz : scalarFin n z ^ d ∈ K) :
    action κ e K z ^ d = 1 := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  rw [← map_pow] at hz ⊢
  rw [action_val, one_apply_eq_self]
  simpa only [MonoidHom.one_apply, one_smul] using mem_levelSpace.mp f.property ⟨_, hz⟩

theorem fixed_mem {z : unitary (𝔸f E)} {f : levelSpace (algFormRep κ e) K}
    (hf : action κ e K z f = f) :
    f.val ∈ levelSpace (algFormRep κ e) (K ⊔ zpowers (scalarFin n z)) := by
  let g : Gf E n → WeylIndex n κ → ℂ := f.val
  have hk : K ≤ rightStabilizer g := fun k h x ↦ by
    simpa using levelSpace_smoothFormRep_apply f.property 1 x ⟨k, h⟩
  have hz : scalarFin n z ∈ rightStabilizer g := fun x ↦ by
    have he : (algFormRep κ e (scalarFin n z) f.val).val x = g x := by rw [← action_val, hf]
    simpa using he
  refine mem_levelSpace.mpr fun k ↦ ?_
  ext x a
  have hh : g (x * k) = g x := sup_le hk (zpowers_le.mpr hz) k.property x
  simpa using congrFun hh a

abbrev difference {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) : Module.End ℂ V :=
  1 - T

variable [IsLevel K]

/-- At free levels the change of dimension is the relative index. -/
theorem index_dimension {J : Subgroup (Gf E n)} [IsLevel J] (h : K ≤ J)
    (hf : ∀ x, classAut stdRatPoints J x = ⊥)
    (hk : ∀ x, classAut stdRatPoints K x = ⊥) :
    K.relIndex J * finrank ℂ (levelSpace (algFormRep κ e) J) =
      finrank ℂ (levelSpace (algFormRep κ e) K) := by
  have he : (K.relIndex J : ℝ) * finrank ℂ (levelSpace (algFormRep κ e) J) =
      finrank ℂ (levelSpace (algFormRep κ e) K) := by
    simp only [finrank_levelSpace_smoothFormRep hf, finrank_levelSpace_smoothFormRep hk,
      Nat.cast_mul, mul_assoc, card_classes_eq_classSum hf, card_classes_eq_classSum hk,
      classSum_one_of_le h]
  exact_mod_cast he

/-- A scalar of order `d` modulo the given level costs at most one
dimension in each `d` when taking the scalar trace. -/
theorem fixed_dimension {z : unitary (𝔸f E)} {d : ℕ}
    (hz : scalarFin n z ∈ stdLevel E n)
    (hord : ∀ i : ℕ, scalarFin n z ^ i ∈ K → d ∣ i)
    (hfree : ∀ x, classAut stdRatPoints (K ⊔ zpowers (scalarFin n z)) x = ⊥)
    (hk : ∀ x, classAut stdRatPoints K x = ⊥) :
    d * finrank ℂ (LinearMap.ker (difference (V := levelSpace (algFormRep κ e) K) (operator κ e K z))) ≤
      finrank ℂ (levelSpace (algFormRep κ e) K) := by
  let J := K ⊔ zpowers (scalarFin n z)
  have hJ : IsLevel J :=
    ⟨sup_le IsLevel.le (zpowers_le.mpr hz), Subgroup.isOpen_mono le_sup_left IsLevel.isOpen⟩
  have hindex : d ≤ K.relIndex J := by
    obtain ⟨i, hi, hle, hiK, _⟩ := exists_pow_mem_of_relIndex_ne_zero
      (hJ.isCompact.relIndex_ne_zero (IsLevel.isOpen (K := K)))
      (show scalarFin n z ∈ J from zpowers_le.mp le_sup_right)
    exact (Nat.le_of_dvd hi (hord i hiK)).trans hle
  have hker : finrank ℂ (LinearMap.ker (difference (V := levelSpace (algFormRep κ e) K) (operator κ e K z))) ≤
      finrank ℂ (levelSpace (algFormRep κ e) J) := by
    rw [← finrank_map_subtype_eq]
    refine finrank_mono (map_le_iff_le_comap.mpr fun f hf ↦ ?_)
    exact fixed_mem κ e K (sub_eq_zero.mp (LinearMap.mem_ker.mp hf)).symm
  exact (Nat.mul_le_mul hindex hker).trans_eq (index_dimension κ e K le_sup_left hfree hk)

end Colmez.RankScalar
