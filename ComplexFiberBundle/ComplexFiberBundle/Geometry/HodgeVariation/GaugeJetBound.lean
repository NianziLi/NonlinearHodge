import ComplexFiberBundle.Geometry.HodgeVariation.SpatialDefect
import Mathlib

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


/-- Uniform local L² estimates of real directional derivatives. -/
def JetBound (U : Set ℂ) (k : ℕ) (f : ℕ → ℂ → ℂ) : Prop :=
  (∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z) ∧
  ∀ l : List ℂ, l.length ≤ k → ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n,
    lpNorm (spatial l (f n)) 2 (volume.restrict K) ≤ C

namespace JetBound
variable {U : Set ℂ} {k : ℕ} {f g : ℕ → ℂ → ℂ}

theorem mono (h : JetBound U k f) {m : ℕ} (hm : m ≤ k) : JetBound U m f :=
  ⟨h.1,fun l hl => h.2 l (hl.trans hm)⟩

theorem order_zero (h : JetBound U k f) :
    ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C :=
  h.2 [] (Nat.zero_le _)

theorem of_order_zero (hs : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C) :
    JetBound U 0 f := by
  refine ⟨hs,?_⟩
  intro l hl
  have hl' : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  subst l
  exact h

theorem congr (h : JetBound U k f) (hU : IsOpen U) (he : ∀ n z, z ∈ U → f n z = g n z) :
    JetBound U k g := by
  have hn (n : ℕ) {z : ℂ} (hz : z ∈ U) : f n =ᶠ[𝓝 z] g n :=
    (hU.eventually_mem hz).mono (he n)
  refine ⟨fun n z hz => (h.1 n z hz).congr_of_eventuallyEq (hn n hz).symm,?_⟩
  intro l hl K hK hs
  obtain ⟨C,hC⟩ := h.2 l hl K hK hs
  refine ⟨C,fun n => ?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (g := spatial l (f n))
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => spatial_congr (hn n (hs hz)).symm l)]
  exact hC n

theorem spatial_append (l r : List ℂ) (u : ℂ → ℂ) :
    spatial (l ++ r) u = spatial l (spatial r u) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.cons_append,spatial,ih]

theorem first (h : JetBound U (k+1) f) (v : ℂ) :
    JetBound U k (fun n z => fderiv ℝ (f n) z v) := by
  refine ⟨fun n z hz => spatial_smooth (h.1 n z hz) [v],?_⟩
  intro l hl
  have ha := h.2 (l ++ [v]) (by simp [hl])
  simp only [spatial_append] at ha
  exact ha

theorem succ (h : JetBound U 0 f)
    (hd : ∀ v : ℂ, JetBound U k (fun n z => fderiv ℝ (f n) z v)) :
    JetBound U (k+1) f := by
  refine ⟨h.1,?_⟩
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact h.order_zero
  | append_singleton l v _ =>
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hl
    simp only [spatial_append]
    exact (hd v).2 l (by omega)

end JetBound
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end