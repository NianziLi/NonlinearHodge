import NonlinearBKNMorphism.Geometry.HarmonicMetric.CentralInvolution

/-!
# The sign involution near an elementary modification

In a local frame consisting of (e₊,e₋) and (t e₊,0), the sign
involution on the split bundle sends [a:b] to [−a:b+2a/t].
In the source chart z=a/b and target chart w=b/a, its derivative
at z=−t/2 is 4/t². We compute the effect on an arbitrary cscK metric.
-/

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Algebra.LieGroups.CentralCover

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 10


def flip (t : ℝ) (x : Coord 2) : Coord 2 := ![x 0,-2 / (t:ℂ) - (x 1)⁻¹]

def point (t : ℝ) : Coord 2 := ![0,-(t : ℂ)/2]

def axis : Coord 2 := ![0,1]

theorem flip_point {t : ℝ} (ht : t ≠ 0) : flip t (point t) = 0 := by
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  funext i
  fin_cases i
  · rfl
  · change -2 / (t : ℂ) - (-(t:ℂ)/2)⁻¹ = 0
    field_simp
    ring

theorem flip_hol {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ (flip t) (point t) := by
  have h : point t 1 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht)) (by norm_num)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact differentiableAt_apply (0 : Fin 2) (point t)
  · exact (differentiableAt_const (c := -2 / (t:ℂ))).sub
      ((differentiableAt_apply (1 : Fin 2) (point t)).inv h)

theorem flip_derivative {t : ℝ} (ht : t ≠ 0) (v : Coord 2) (hv : v 0 = 0) :
    fderiv ℝ (flip t) (point t) v = (4/t^2 : ℝ) • v := by
  let x := point t
  let γ := fun s : ℝ => x + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hx : γ 0 = x := by simp [γ]
  have h := ((flip_hol ht).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hx.symm
  have hne : γ 0 1 ≠ 0 := by
    rw [hx]
    exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht)) (by norm_num)
  funext i
  fin_cases i
  · have h₀ := (hasDerivAt_pi.mp h 0).unique (hasDerivAt_pi.mp hγ 0)
    exact h₀.trans (by change v 0 = (4/t^2 : ℝ) • v 0; rw [hv,smul_zero])
  · have h₁ := (hasDerivAt_const (0:ℝ) (-2 / (t:ℂ))).sub
      ((hasDerivAt_pi.mp hγ 1).inv hne)
    have e := (hasDerivAt_pi.mp h 1).unique h₁
    refine e.trans ?_
    rw [hx]
    change 0 - -(v 1) / (-(t:ℂ)/2)^2 = (4/t^2 : ℝ) • v 1
    rw [Complex.real_smul]
    push_cast
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp
    ring

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 2) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord 2) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas 2 Y ι} {om : Forms 2 Y}

theorem norm_relation (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch 2 Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r)
    (z : G.carrier) (hz : z * z = 1) (h₀ : z ∈ connectedComponent (1 : G.carrier))
    (hZ : ∀ k ∈ connectedComponent (1 : G.carrier), k * z = z * k)
    {t : ℝ} (ht : t ≠ 0)
    (p q : Patch 2 Y) (hp : point t ∈ p.dom) (hq : 0 ∈ q.dom)
    (hflip : ∀ᶠ x in 𝓝 (point t), (A.act z).e (p.param x) = q.param (flip t x)) :
    t^4 * om p (point t) axis (Complex.I • axis) =
      16 * om q 0 axis (Complex.I • axis) := by
  have h := ho.2 (move (A.act z) p) q (point t) (flip t) hp
    (by rwa [flip_point ht]) (flip_hol ht) hflip axis (Complex.I • axis)
  change pull (A.act z) om p (point t) axis (Complex.I • axis) = _ at h
  rw [central_isometry A ho hL hc z hz h₀ hZ,flip_point ht,
    flip_derivative ht axis rfl,flip_derivative ht (Complex.I • axis)
      (by simp [axis])] at h
  rw [h,map_smul (om q 0) (4/t^2 : ℝ),smul_apply,
    map_smul (om q 0 axis) (4/t^2 : ℝ),smul_eq_mul,smul_eq_mul]
  field_simp
  ring

end NonlinearBKNMorphism.Polarized.Jumping
