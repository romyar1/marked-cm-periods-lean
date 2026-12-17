import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite groups in §§1–2. Embeddings of a Galois CM field are
identified with its Galois group using the distinguished mark as origin.
The action on embeddings is on the left. -/

noncomputable section
open scoped Classical
open Finset

namespace SharedLean.CM

variable {G : Type*} [Group G]

/-- The central involution acting as complex conjugation. -/
structure Conjugation (G : Type*) [Group G] where
  val : G
  sq : val * val = 1
  nontrivial : val ≠ 1
  central : ∀ g : G, g * val = val * g

namespace Conjugation

variable (c : Conjugation G)

@[simp] theorem twice (g : G) : c.val * (c.val * g) = g := by
  rw [← mul_assoc, c.sq, one_mul]

@[simp] theorem moves (g : G) : c.val * g ≠ g := by
  intro h
  exact c.nontrivial (mul_right_cancel (h.trans (one_mul g).symm))

/-- A type chooses exactly one embedding in each conjugate pair. -/
abbrev CMType := { S : Set G // ∀ x, c.val * x ∈ S ↔ x ∉ S }

theorem type_exists [Fintype G] : Nonempty c.CMType := by
  let e := Fintype.equivFin G
  refine ⟨⟨{x | e x < e (c.val * x)}, fun x => ?_⟩⟩
  change e (c.val * x) < e (c.val * (c.val * x)) ↔ ¬e x < e (c.val * x)
  rw [c.twice, not_lt, lt_iff_le_and_ne]
  exact and_iff_left (e.injective.ne (c.moves x))

/-- Complementary CM type. -/
def opposite (S : c.CMType) : c.CMType :=
  ⟨S.valᶜ, fun x => not_congr (S.property x)⟩

/-- Relabel the embeddings so that the given mark is at the identity. -/
def rebase (S : c.CMType) (τ : G) : c.CMType :=
  ⟨{x | x * τ ∈ S.val}, fun x => by
    change (c.val * x) * τ ∈ S.val ↔ x * τ ∉ S.val
    rw [mul_assoc, S.property]⟩

/-- Prescribe a sign at one real place, leaving every other place alone. -/
def chooseAt (S : c.CMType) (x : G) : c.CMType :=
  ⟨{y | y = x ∨ (y ≠ c.val * x ∧ y ∈ S.val)}, fun y => by
    have h : c.val * y = x ↔ y = c.val * x :=
      ⟨fun e => by rw [← e, c.twice], fun e => by rw [e, c.twice]⟩
    simp only [Set.mem_ofPred_eq, h, S.property]
    by_cases hy : y = x
    · subst y
      simp [Ne.symm (c.moves x)]
    by_cases hc : y = c.val * x
    · simp [hc, c.moves x]
    simp [hy, hc]⟩

/-- Condition on the class functions of Theorem 1.1. -/
def Balanced (u : G → ℂ) : Prop := ∃ k : ℂ, ∀ g, u g + u (c.val * g) = k

end Conjugation

/-- Complex indicator, used for both embeddings and group elements. -/
def ind {X : Type*} (S : Set X) (x : X) : ℂ := if x ∈ S then 1 else 0

def IsClass (u : G → ℂ) : Prop := ∀ s g : G, u (s * g * s⁻¹) = u g

/-- Inversion on functions. No conjugation of values is intended. -/
def dual : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun u g := u (g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G]

/-- Conjugacy averaging with the normalization of §1. -/
def av : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun u g := (Fintype.card G : ℂ)⁻¹ * ∑ s : G, u (s * g * s⁻¹)
  map_add' u v := by ext g : 1; simp [sum_add_distrib, mul_add]
  map_smul' a u := by
    ext g : 1
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring

theorem av_apply (u : G → ℂ) (g : G) :
    av u g = (Fintype.card G : ℂ)⁻¹ * ∑ s : G, u (s * g * s⁻¹) := rfl

theorem av_class (u : G → ℂ) : IsClass (av u) := by
  intro s g
  simp only [av_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight s) _ _ (by intro t; simp [mul_assoc])

theorem av_of_class {u : G → ℂ} (h : IsClass u) : av u = u := by
  funext g
  unfold IsClass at h
  simp [av_apply, h, nsmul_eq_mul, Fintype.card_ne_zero]

@[simp] theorem av_one : av (1 : G → ℂ) = 1 := av_of_class (fun _ _ => rfl)

theorem av_dual (u : G → ℂ) : av (dual u) = dual (av u) := by
  funext g
  simp [av_apply, dual, mul_assoc]

/-- Averaging preserves the constant pair-sum, including for nonreal functions. -/
theorem Conjugation.Balanced.av {c : Conjugation G} {u : G → ℂ} (h : c.Balanced u) :
    c.Balanced (SharedLean.CM.av u) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun g => ?_⟩
  have e (s : G) : s * (c.val * g) * s⁻¹ = c.val * (s * g * s⁻¹) := by
    rw [← mul_assoc, c.central]; simp only [mul_assoc]
  simp only [av_apply, ← mul_add, ← sum_add_distrib, e, hk]
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

/-- The function before conjugacy averaging in §1. -/
def markedRaw {X : Type*} [MulAction G X] (S : Set X) (τ : X) (g : G) : ℂ :=
  ind S (g • τ)

def marked {X : Type*} [MulAction G X] (S : Set X) (τ : X) : G → ℂ :=
  av (markedRaw S τ)

/-- The sum of the marked class functions, denoted by A⁰ in the paper. -/
def total {X : Type*} [Fintype X] [MulAction G X] (S : Set X) : G → ℂ :=
  ∑ τ ∈ univ.filter (· ∈ S), marked S τ

omit [Fintype G] in
theorem Conjugation.type_pair (c : Conjugation G) (S : c.CMType) (x : G) :
    ind S.val x + ind S.val (c.val * x) = 1 := by
  by_cases hx : x ∈ S.val <;> simp [ind, S.property, hx]

theorem Conjugation.marked_pair (c : Conjugation G) (S : c.CMType) (τ g : G) :
    marked S.val τ g + marked S.val τ (c.val * g) = 1 := by
  have e (s : G) : s * (c.val * g) * s⁻¹ * τ = c.val * (s * g * s⁻¹ * τ) := by
    rw [← mul_assoc, c.central]
    simp only [mul_assoc]
  simp only [marked, av_apply, markedRaw, smul_eq_mul, ← mul_add, ← sum_add_distrib,
    e, c.type_pair]
  simp [Fintype.card_ne_zero]

end SharedLean.CM
