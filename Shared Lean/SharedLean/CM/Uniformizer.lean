import SharedLean.CM.LocalGenerator
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Congruence of two maps on a uniformizer

Suppose two homomorphisms from a Dedekind domain have the same
reduction at P. For finite residue field downstairs, agreement on
any uniformizer modulo P^n implies agreement everywhere modulo P^n.
The target need not be unramified over the source.
-/
noncomputable section
open Finset
namespace SharedLean.CM
variable {R S : Type*} [CommRing R] [CommRing S] {P : Ideal S}
    {σ τ : R →+* S} {n : ℕ}

private theorem gain_on_square (he : ∀ a, σ a - τ a ∈ P)
    (h : ∀ a, σ a - τ a ∈ P ^ n) {y : R} (hy : y ∈ P.comap τ ^ 2) :
    σ y - τ y ∈ P ^ (n + 1) := by
  rw [sq] at hy
  refine Submodule.mul_induction_on (C := fun a => σ a - τ a ∈ P ^ (n + 1)) hy ?_ ?_
  · intro a ha b hb
    have hb' : σ b ∈ P := by simpa only [sub_add_cancel] using P.add_mem (he b) (Ideal.mem_comap.mp hb)
    have h₁ := Ideal.mul_mem_mul (h a) hb'
    have h₂ := Ideal.mul_mem_mul (h b) (Ideal.mem_comap.mp ha)
    rw [pow_succ, map_mul, map_mul]
    convert (P ^ n * P).add_mem h₁ h₂ using 1
    ring
  · intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb

private theorem gain_on_power {q : ℕ} (hq : (q : S) ∈ P) {x y : S}
    (h : x - y ∈ P) (hn : x - y ∈ P ^ n) :
    x ^ q - y ^ q ∈ P ^ (n + 1) := by
  rw [pow_succ', ← geom_sum₂_mul]
  refine Ideal.mul_mem_mul ?_ hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  have hc : (q : S ⧸ P) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
  simp only [map_mul, map_pow, Ideal.Quotient.eq.mpr h, geom_sum₂_self, hc, zero_mul]

variable [IsDedekindDomain R]

theorem congruent_of_uniformizer [hp : (P.comap τ).IsMaximal] [Finite (R ⧸ P.comap τ)]
    (hn : P.comap τ ≠ ⊥) (he : ∀ a, σ a - τ a ∈ P)
    {t : R} (ht : t ∈ P.comap τ) (ht' : t ∉ P.comap τ ^ 2)
    (hx : σ t - τ t ∈ P ^ n) (a : R) :
    σ a - τ a ∈ P ^ n := by
  let _ := Ideal.Quotient.field (P.comap τ)
  let _ := Fintype.ofFinite (R ⧸ P.comap τ)
  let q := Fintype.card (R ⧸ P.comap τ)
  have hq : (q : S) ∈ P := by
    have hq' : (q : R) ∈ P.comap τ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact FiniteField.cast_card_eq_zero _
    simpa only [map_natCast] using Ideal.mem_comap.mp hq'
  induction n generalizing a with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    have h (b : R) : σ b - τ b ∈ P ^ n := ih (Ideal.pow_le_pow_right (Nat.le_succ _) hx) b
    have hpow := gain_on_power hq (he a) (h a)
    have ha : a ^ q - a ∈ P.comap τ := by
      rw [← Ideal.Quotient.eq, map_pow]
      exact FiniteField.pow_card _
    have hl := uniformizer_layer hp hn ht ht' 1
    rw [pow_one, pow_one] at hl
    rw [← hl] at ha
    obtain ⟨b, hb, y, hy, hy'⟩ := Submodule.mem_sup.mp ha
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have h1 : σ (z * t) - τ (z * t) ∈ P ^ (n + 1) := by
      have h₂ := Ideal.mul_mem_mul (h z) (Ideal.mem_comap.mp ht)
      rw [← pow_succ] at h₂
      rw [map_mul, map_mul]
      convert (P ^ (n + 1)).add_mem ((P ^ (n + 1)).mul_mem_left (σ z) hx) h₂ using 1
      ring
    have h2 : σ (a ^ q - a) - τ (a ^ q - a) ∈ P ^ (n + 1) := by
      rw [← hy', map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ h1 (gain_on_square he h hy)
    rw [map_sub, map_sub, map_pow, map_pow] at h2
    convert (P ^ (n + 1)).sub_mem hpow h2 using 1
    ring

variable [IsDedekindDomain S]

theorem uniformizer_order [hp : (P.comap τ).IsMaximal] [Finite (R ⧸ P.comap τ)]
    (hn : P.comap τ ≠ ⊥) (he : ∀ a, σ a - τ a ∈ P)
    {t : R} (ht : t ∈ P.comap τ) (ht' : t ∉ P.comap τ ^ 2) :
    multiplicity P (Ideal.span {σ t - τ t}) =
      multiplicity P (Ideal.span (Set.range fun a => σ a - τ a)) := by
  have h : emultiplicity P (Ideal.span {σ t - τ t}) =
      emultiplicity P (Ideal.span (Set.range fun a => σ a - τ a)) := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro m
    rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.span_le]
    exact ⟨fun hm _ ⟨a, ha⟩ => ha ▸ congruent_of_uniformizer hn he ht ht' hm a,
      fun h => h (Set.mem_range_self _)⟩
  exact multiplicity_eq_of_emultiplicity_eq h

end SharedLean.CM
