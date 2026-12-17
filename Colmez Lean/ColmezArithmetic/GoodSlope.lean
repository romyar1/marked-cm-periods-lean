import ColmezArithmetic.FixedBalance
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Primitive bidegrees and one-variable series

A primitive ray is precisely the nonnegative kernel of a single
integer grading. On series supported on that ray, restricting the
coefficient function to the multiples of its generator is multiplicative.
-/

noncomputable section
namespace Colmez.Local.Good

open Finset MvPowerSeries

def bideg (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j

@[simp] theorem bideg_false (i j : ℕ) : bideg i j false = i := by simp [bideg]
@[simp] theorem bideg_true (i j : ℕ) : bideg i j true = j := by simp [bideg]
@[simp] theorem bideg_zero : bideg 0 0 = 0 := by simp [bideg]
@[simp] theorem bideg_eta (d : Bool →₀ ℕ) : bideg (d false) (d true) = d := by
  ext i; cases i <;> simp

def slope (r s : ℕ) : (Bool →₀ ℕ) →+ ℤ where
  toFun d := (d false : ℤ) * s - (d true : ℤ) * r
  map_zero' := by simp
  map_add' := by intro m n; simp; ring

def multiples (r s : ℕ) : ℕ →+ (Bool →₀ ℕ) where
  toFun n := bideg (r*n) (s*n)
  map_zero' := by simp
  map_add' := by intro m n; ext i; cases i <;> simp [mul_add]

variable {r s : ℕ}

theorem multiples_apply (r s n : ℕ) : multiples r s n = bideg (r*n) (s*n) := rfl

theorem multiples_injective (hr : 0 < r) : Function.Injective (multiples r s) := by
  intro a b h
  have he := congrArg (fun d => d false) h
  simp only [multiples_apply,bideg_false] at he
  exact Nat.eq_of_mul_eq_mul_left hr he

theorem slope_zero_iff (d : Bool →₀ ℕ) : slope r s d = 0 ↔ d false * s = d true * r := by
  change (d false : ℤ) * s - (d true : ℤ) * r = 0 ↔ _
  rw [sub_eq_zero]
  exact_mod_cast Iff.rfl

@[simp] theorem slope_multiples (r s n : ℕ) : slope r s (multiples r s n) = 0 := by
  rw [slope_zero_iff,multiples_apply,bideg_false,bideg_true]
  ring

theorem eq_multiple (hr : 0 < r) (hc : r.Coprime s) {d : Bool →₀ ℕ}
    (hd : slope r s d = 0) : ∃ n, multiples r s n = d := by
  have he := (slope_zero_iff d).mp hd
  have hdiv : r ∣ d false := hc.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨n,hn⟩ := hdiv
  have ht : d true = s*n := Nat.eq_of_mul_eq_mul_right hr (by rw [← he,hn]; ring)
  exact ⟨n,by rw [multiples_apply,← hn,← ht,bideg_eta]⟩

variable {K : Type} [CommRing K] {F G : MvPowerSeries Bool K}

def slice (r s : ℕ) (F : MvPowerSeries Bool K) : PowerSeries K :=
  PowerSeries.mk fun n => coeff (multiples r s n) F

@[simp] theorem coeff_slice (r s n : ℕ) (F : MvPowerSeries Bool K) :
    PowerSeries.coeff n (slice r s F) = coeff (multiples r s n) F :=
  PowerSeries.coeff_mk ..

def Supported (r s : ℕ) (F : MvPowerSeries Bool K) : Prop :=
  ∀ d, slope r s d ≠ 0 → coeff d F = 0

theorem slice_mul (hr : 0 < r) (hc : r.Coprime s) (hF : Supported r s F) (hG : Supported r s G) :
    slice r s (F * G) = slice r s F * slice r s G := by
  ext n
  let m := multiples r s
  let f : ℕ × ℕ → (Bool →₀ ℕ) × (Bool →₀ ℕ) := Prod.map m m
  have hmi : Function.Injective m := multiples_injective hr
  have hi : Function.Injective f := hmi.prodMap hmi
  have hs : (antidiagonal n).image f ⊆ antidiagonal (m n) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
    rw [mem_antidiagonal] at hij ⊢
    exact (map_add m i j).symm.trans (congrArg m hij)
  rw [coeff_slice,coeff_mul,PowerSeries.coeff_mul,← sum_subset hs, sum_image hi.injOn]
  · exact sum_congr rfl fun ij _ => by rw [coeff_slice,coeff_slice]; rfl
  · rintro ⟨u,v⟩ huv hn
    have he : u + v = m n := mem_antidiagonal.mp huv
    by_cases hu : slope r s u = 0
    · by_cases hv : slope r s v = 0
      · obtain ⟨i,rfl⟩ := eq_multiple hr hc hu
        obtain ⟨j,rfl⟩ := eq_multiple hr hc hv
        exact False.elim (hn (mem_image.mpr ⟨(i,j),mem_antidiagonal.mpr
          (hmi ((map_add m i j).trans he)),rfl⟩))
      · exact mul_eq_zero_of_right _ (hG v hv)
    · exact mul_eq_zero_of_left (hF u hu) _

end Colmez.Local.Good
