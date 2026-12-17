import Colmez.SeesawCut
import Mathlib.Data.Fintype.BigOperators

/-!
# The actual product indexing a cut sum

With no repeated coordinate the successive sums are exactly one sum
over the dependent product of the given finite sets. The extension
by the original tuple off the selected coordinates is canonical.
-/
noncomputable section
open Function Finset
open scoped Classical
namespace Colmez.Seesaw

variable {Y : ℕ → Type*} (Ω : ∀ i, Finset (Y i))

abbrev Choices (l : List ℕ) := ∀ i : ↥l.toFinset, ↥(Ω i.val)

def fillChoices {l : List ℕ} (y : ∀ i, Y i) (a : Choices Ω l) (i : ℕ) : Y i :=
  if h : i ∈ l.toFinset then (a ⟨i,h⟩).val else y i

private def consChoices (k : ℕ) (l : List ℕ) (a : ↥(Ω k) × Choices Ω l) :
    Choices Ω (k::l) := fun ⟨i,hi⟩ ↦
  if e : i = k then e.symm ▸ a.1 else a.2 ⟨i,by simpa [e] using hi⟩

private def splitChoices (k : ℕ) (l : List ℕ) (a : Choices Ω (k::l)) :
    ↥(Ω k) × Choices Ω l :=
  ⟨a ⟨k,by simp⟩,fun ⟨i,hi⟩ ↦ a ⟨i,by simp [List.mem_toFinset.mp hi]⟩⟩

private def consEquiv (k : ℕ) (l : List ℕ) (hk : k ∉ l) :
    ↥(Ω k) × Choices Ω l ≃ Choices Ω (k::l) where
  toFun := consChoices Ω k l
  invFun := splitChoices Ω k l
  left_inv a := by
    refine Prod.ext (by simp [splitChoices,consChoices]) ?_
    funext ⟨i,hi⟩
    have h : i ≠ k := fun e ↦ hk (e ▸ List.mem_toFinset.mp hi)
    simp [splitChoices,consChoices,h]
  right_inv a := by
    funext ⟨i,hi⟩
    by_cases h : i = k
    · subst i
      simp [splitChoices,consChoices]
    · simp [splitChoices,consChoices,h]

private theorem fill_cons (k : ℕ) (l : List ℕ) (hk : k ∉ l)
    (y : ∀ i, Y i) (b : ↥(Ω k)) (a : Choices Ω l) :
    fillChoices Ω y (consEquiv Ω k l hk (b,a)) = fillChoices Ω (update y k b.val) a := by
  funext i
  by_cases h : i = k
  · subst i
    simp [consEquiv,consChoices,fillChoices,hk]
  · by_cases hi : i ∈ l <;> simp [consEquiv,consChoices,fillChoices,h,hi]

theorem sum_choices {D : Type*} [AddCommGroup D] (d : (∀ i, Y i) → D) (l : List ℕ)
    (hl : l.Nodup) (y : ∀ i, Y i) : cutSum Ω d l y = ∑ t : Choices Ω l, d (fillChoices Ω y t) := by
  induction l generalizing y with
  | nil =>
    have h (t : Choices Ω []) : fillChoices Ω y t = y := by ext i; simp [fillChoices]
    let : IsEmpty (↥([] : List ℕ).toFinset) := ⟨fun t ↦ by simpa using t.property⟩
    rw [Fintype.sum_unique, h, cutSum]
  | cons k l ih =>
    obtain ⟨hk,hl'⟩ := List.nodup_cons.mp hl
    rw [← (consEquiv Ω k l hk).sum_comp, Fintype.sum_prod_type, cutSum, ← Finset.sum_coe_sort]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [ih hl']
    exact sum_congr rfl fun a _ ↦ congrArg d (fill_cons Ω k l hk y b a).symm

end Colmez.Seesaw
