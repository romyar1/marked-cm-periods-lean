import ColmezArithmetic.LineModulus
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup

/-!
# Compatibility of the character test with completion

The lower group acts trivially on a relative character exactly when
the corresponding lower group of the completed extension does. We
transport both the order and the kernel test through the decomposition
group, including level zero.
-/
noncomputable section
open SharedLean.CM NumberField IsDedekindDomain Finset MulAction
open TauCeti.LocalFieldsRamification
open scoped Classical AdicCompletionExtension Pointwise
namespace Colmez
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (χ : (K ≃ₐ[F] K) →* ℂ)
local notation "A" => (K ≃ₐ[F] K)

def completedLine : (w.adicCompletion K ≃ₐ[v.adicCompletion F] w.adicCompletion K) →* ℂ :=
  χ.comp ((stabilizer A w.asIdeal).subtype.comp
    (HeightOneSpectrum.decompositionEquiv v w).symm.toMonoidHom)

theorem lowerGroup_ker_iff (j : ℕ) :
    lowerGroup A w.asIdeal j ≤ χ.ker ↔
      lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion K) j ≤
        (completedLine v w χ).ker := by
  have hh : w.asIdeal.ramificationGroup A j = lowerGroup A w.asIdeal j :=
    Ideal.ramificationGroup_def w.asIdeal j
  rw [← hh, ← HeightOneSpectrum.map_ramificationGroup_decompositionHom v w j,
    ← Ideal.ramificationGroup_subgroupOf]
  have he (x : stabilizer A w.asIdeal) :
      completedLine v w χ (HeightOneSpectrum.decompositionHom v w x) = χ x.val := by
    let e := HeightOneSpectrum.decompositionEquiv v w
    change χ (e.symm (e x)).val = χ x.val
    rw [e.symm_apply_apply]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    rw [MonoidHom.mem_ker, he]
    exact h hx
  · intro h x hx
    let y : stabilizer A w.asIdeal := ⟨x,w.asIdeal.ramificationGroup_le_stabilizer j hx⟩
    have ht := h (Subgroup.mem_map.mpr ⟨y,hx,rfl⟩)
    rw [MonoidHom.mem_ker, he] at ht
    exact ht

theorem lowerGroup_order (j : ℕ) :
    Nat.card (lowerGroup A w.asIdeal j) =
      Nat.card (lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion K) j) := by
  have hh : w.asIdeal.ramificationGroup A j = lowerGroup A w.asIdeal j :=
    Ideal.ramificationGroup_def w.asIdeal j
  rw [← hh]
  exact HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w j

theorem conductorNumerator_completed :
    conductorNumerator χ w.asIdeal =
      ∑ j ∈ range (ramificationCutoff A w.asIdeal),
        if lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion K) j ≤
          (completedLine v w χ).ker then 0
        else Nat.card (lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion K) j) := by
  unfold conductorNumerator
  refine sum_congr rfl fun j _ => ?_
  simp only [lowerGroup_ker_iff v w χ j, lowerGroup_order v w j]

theorem completed_cutoff :
    lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion K)
      (ramificationCutoff A w.asIdeal) ≤ (completedLine v w χ).ker := by
  let : FaithfulSMul A (𝓞 K) := IsGaloisGroup.faithful (𝓞 F)
  rw [← lowerGroup_ker_iff, lowerGroup_trivial w.prime le_rfl]
  exact bot_le

end Colmez
