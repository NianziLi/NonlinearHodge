import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import Mathlib.Analysis.Convex.Slope
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


/-- The same factor i∂∂̄ as in the potential coordinates. -/
structure Endpoint (Ω : Forms n Y) (u : Y → ℝ) : Prop where
  base : Kahler Ω
  smooth : SmoothPotential (n := n) u
  positive : ∃ A : Forms n Y, Kahler A ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b

def localPath (c : Patch n Y) (a : ℝ → Y → ℝ) (p : ℝ × Coord n) := a p.1 (c.param p.2)

/-- The two real second derivatives are evaluated along a complex line
in the space-time strip, projecting away the unused angular variable. -/
def Mixed (Ω : Forms n Y) (c : Patch n Y) (F : ℝ × Coord n → ℝ) (p : ℝ × Coord n) : Prop :=
  ∀ (r s : ℝ) (w : Coord n), 0 ≤ 2 * Ω c p.2 w (Complex.I • w) +
    fderiv ℝ (fderiv ℝ F) p (r,w) (r,w) +
    fderiv ℝ (fderiv ℝ F) p (s,Complex.I • w) (s,Complex.I • w)

/-- Smooth subgeodesics with prescribed upper boundary values. -/
structure Subgeodesic (Ω : Forms n Y) (u v : Y → ℝ) (a : ℝ → Y → ℝ) : Prop where
  start : ∀ y, a 0 y ≤ u y
  finish : ∀ y, a 1 y ≤ v y
  convex : ∀ y, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => a t y)
  smooth : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (localPath c a) (Ioo (0 : ℝ) 1 ×ˢ c.dom)
  mixed : ∀ c : Patch n Y, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ c.dom, Mixed Ω c (localPath c a) p

def values (Ω : Forms n Y) (u v : Y → ℝ) (t : ℝ) (y : Y) : Set ℝ :=
  {r | ∃ a, Subgeodesic Ω u v a ∧ a t y = r}

def envelope (Ω : Forms n Y) (u v : Y → ℝ) (t : ℝ) (y : Y) :=
  sSup (values Ω u v t y)

def chord (u v : Y → ℝ) (t : ℝ) (y : Y) := (1-t)*u y + t*v y

variable {a : ℝ → Y → ℝ} {t : ℝ}

theorem Subgeodesic.le_chord (ha : Subgeodesic Ω u v a)
    (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) : a t y ≤ chord u v t y := by
  have h := (ha.convex y).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (ha.start y) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (ha.finish y) ht.1))

theorem values_bdd (Ω : Forms n Y) (u v : Y → ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) :
    BddAbove (values Ω u v t y) := by
  refine ⟨chord u v t y,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ha.le_chord ht y

theorem Subgeodesic.le_envelope (ha : Subgeodesic Ω u v a)
    (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) : a t y ≤ envelope Ω u v t y :=
  le_csSup (values_bdd Ω u v ht y) ⟨a,ha,rfl⟩

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

theorem affine_hess {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (L : E →L[ℝ] ℝ) (b : ℝ) :
    fderiv ℝ (fderiv ℝ (fun p => f p + (L p + b))) x = fderiv ℝ (fderiv ℝ f) x := by
  have eg : fderiv ℝ (fun p => f p + (L p + b)) =ᶠ[𝓝 x] fun z => fderiv ℝ f z + L := by
    filter_upwards [((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with z hz
    exact (((hz.differentiableAt (by simp)).hasFDerivAt).add
      (L.hasFDerivAt.add_const b)).fderiv
  rw [eg.fderiv_eq]
  exact (((hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasFDerivAt.add_const L).fderiv

theorem Endpoint.affine (hu : Endpoint Ω u) (m b : ℝ) (p q : Y → ℝ)
    (h₀ : ∀ y, u y + b ≤ p y) (h₁ : ∀ y, u y + (m + b) ≤ q y) :
    Subgeodesic Ω p q (fun t y => u y + (m*t + b)) := by
  let L : (ℝ × Coord n) →L[ℝ] ℝ := m • ContinuousLinearMap.fst ℝ ℝ (Coord n)
  have h (c : Patch n Y) (z : ℝ × Coord n) (hz : z.2 ∈ c.dom) :
      ContDiffAt ℝ ∞ ((u ∘ c.param) ∘ Prod.snd) z :=
    ((hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz)).comp z contDiffAt_snd
  refine ⟨fun y => by simpa using h₀ y,fun y => by simpa using h₁ y,?_,?_,?_⟩
  · intro y
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ z _ a d _ _ e
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -(u y + b) * e
  · intro c z hz
    exact ((h c z hz.2).add (L.contDiff.contDiffAt.add contDiffAt_const)).contDiffWithinAt
  · intro c z hz r s w
    let f := u ∘ c.param
    let T : (ℝ × Coord n) →L[ℝ] Coord n := ContinuousLinearMap.snd ℝ ℝ (Coord n)
    change 0 ≤ 2 * Ω c z.2 w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ (fun p => (f ∘ T) p + (L p + b))) z (r,w) (r,w) +
      fderiv ℝ (fderiv ℝ (fun p => (f ∘ T) p + (L p + b))) z (s,Complex.I • w) (s,Complex.I • w)
    rw [affine_hess (f ∘ T) (h c z hz.2)]
    have hd (v : ℝ × Coord n) :
        fderiv ℝ (fderiv ℝ (f ∘ T)) z v v = fderiv ℝ (fderiv ℝ f) z.2 v.2 v.2 := by
      rw [secondChain f T z ((hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz.2))
        T.contDiff.contDiffAt]
      have eqf : fderiv ℝ T = fun _ => T := funext fun _ => T.hasFDerivAt.fderiv
      rw [eqf,fderiv_fun_const]
      change fderiv ℝ f z.2 0 + fderiv ℝ (fderiv ℝ f) z.2 v.2 v.2 = _
      rw [map_zero,zero_add]
    rw [hd,hd]
    obtain ⟨A,hA,he⟩ := hu.positive
    have hpos : 0 ≤ A c z.2 w (Complex.I • w) := by
      by_cases hw : w = 0
      · simp [hw]
      exact ((hA.1 c).2.2 z.2 hz.2).2.2.1 w hw |>.le
    rw [he c z.2 hz.2] at hpos
    unfold ddc at hpos
    dsimp only at hpos ⊢
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,sub_neg_eq_add] at hpos
    unfold f
    linarith

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
