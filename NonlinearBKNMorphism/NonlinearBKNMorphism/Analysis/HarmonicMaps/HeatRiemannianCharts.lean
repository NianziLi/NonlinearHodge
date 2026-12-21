import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalEstimates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Riemannian coordinates for the two heat-flow densities

Start from one global metric on each manifold. Pull the metric back to
each fixed chart, construct an orthonormal frame at every coordinate
point and use the Levi-Civita symbols of this very metric. For a target
of nonpositive sectional curvature we identify the radial tensor of the
Jacobi equation with the curvature term in the heat-flow formula.
-/
noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

/-- Apply the orthonormal basis theorem to the single inner product at a
point. This auxiliary norm is confined to the algebraic calculation. -/
private lemma euclideanFrame {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : V → V → ℝ)
    (hs : ∀ v w, B v w = B w v)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (ha : ∀ v w z, B (v+w) z = B v z + B w z)
    (hm : ∀ r : ℝ, ∀ v w, B (r • v) w = r * B v w) :
    ∃ e : Fin (Module.finrank ℝ V) → V, (∀ i, B (e i) (e i) = 1) ∧
      (∀ i j, i ≠ j → B (e i) (e j) = 0) ∧
      ∀ v, (∑ i, B v (e i) • e i) = v := by
  let c : InnerProductSpace.Core ℝ V :=
    { inner := B
      conj_inner_symm := fun v w => by simpa using hs w v
      re_inner_nonneg := fun v => by
        change 0 ≤ B v v
        by_cases hv : v = 0
        · subst v
          exact le_of_eq (by simpa using (hm 0 0 0).symm)
        exact (hp _ hv).le
      add_left := ha
      smul_left := fun v w r => by simpa using hm r v w
      definite := fun v h => by
        by_contra hv
        exact (hp v hv).ne' h }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let e := stdOrthonormalBasis ℝ V
  refine ⟨e,e.inner_eq_one,fun i j h => e.inner_eq_zero h,?_⟩
  intro v
  calc
    _ = ∑ i, B (e i) v • e i := Finset.sum_congr rfl (fun i _ => by rw [hs])
    _ = v := e.sum_repr' v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma spatialFrame_exists [FiniteDimensional ℝ E] {g : E → Bil E} {x : E}
    (hs : ∀ v w, g x v w = g x w v) (hp : ∀ v, v ≠ 0 → 0 < g x v v) :
    ∃ e : Fin (Module.finrank ℝ E) → E, SpatialFrame g x e := by
  obtain ⟨e,hu,ho,he⟩ := euclideanFrame (fun v w => g x v w) hs hp
    (by intros; simp) (by intros; simp)
  exact ⟨e,hu,ho,he⟩

/-- Differentiate the symmetry of the metric components. -/
private lemma diff_symm {g : E → Bil E} {x : E} (hd : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = g y w v) (u v w : E) :
    fderiv ℝ g x u v w = fderiv ℝ g x u w v := by
  have hh : (fun y => g y v w) =ᶠ[𝓝 x] (fun y => g y w v) :=
    hs.mono (fun _ h => h v w)
  have hq (v w : E) : fderiv ℝ (fun y => g y v w) x u =
      fderiv ℝ g x u v w := by
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))).clm_apply
      (hasFDerivAt_const w x (𝕜 := ℝ))
    simpa using DFunLike.congr_fun h.fderiv u
  rw [← hq,hh.fderiv_eq,hq]

lemma leviCivita_properties {g : E → Bil E} {x : E}
    (hd : DifferentiableAt ℝ g x) (hi : (g x).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = g y w v) :
    MetricCompatibleAt g (metricChristoffel g) x ∧
      ∀ v w, metricChristoffel g x v w = metricChristoffel g x w v := by
  have hΓ := isMetricChristoffelAt_metricChristoffel hi
  constructor
  · intro u v w
    rw [hs.self_of_nhds v, hΓ, hΓ, diff_symm hd hs u w v]
    ring
  · intro v w
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro z
    rw [hΓ,hΓ,diff_symm hd hs z w v,add_comm]

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {g : X → Bil E}

omit [FiniteDimensional ℝ E] in
/-- A chart metric is positive definite everywhere on its target. -/
lemma chart_positive (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (a : X) {z : E} (hz : z ∈ (chartAt E a).target) :
    ∀ v, v ≠ 0 → 0 < metricInChart g a z v v := by
  let r := (chartAt E a).symm z
  have hr : r ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hi := (chartTransition_leftInverse hr (mem_chart_source E r)).injective
  intro v hv
  apply hp r
  intro he
  apply hv
  apply hi
  rw [map_zero]
  exact he

/-- Every chart of a smooth Riemannian manifold supplies the local
metric, the Levi-Civita connection, and a pointwise orthonormal basis. -/
def chartSource (hs : ∀ r v w, g r v w = g r w v)
    (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hd : ∀ a r, r ∈ (chartAt E a).source →
      ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r))
    (a : X) : Source E (Fin (Module.finrank ℝ E)) := by
  let c := chartAt E a
  let H := metricInChart g a
  have sym (y v w : E) : H y v w = H y w v := hs _ _ _
  have smooth (y : E) (hy : y ∈ c.target) : ContDiffAt ℝ ∞ H y := by
    have h := hd a (c.symm y) (c.map_target hy)
    rw [c.right_inv hy] at h
    exact h
  have inv (y : E) (hy : y ∈ c.target) : (H y).IsInvertible := by
    have h := metricInChart_isInvertible g hp (c.map_target hy)
    rw [c.right_inv hy] at h
    exact h
  have lc (y : E) (hy : y ∈ c.target) :=
    leviCivita_properties ((smooth y hy).differentiableAt (by simp)) (inv y hy)
      (Eventually.of_forall sym)
  exact
    { U := c.target
      ho := c.open_target
      g := H
      Γ := metricChristoffel H
      hg := fun y hy => ((smooth y hy).of_le (by simp)).contDiffWithinAt
      hs := fun y _ => sym y
      hc := fun y hy => (lc y hy).1
      hd := fun y hy =>
        ((contDiffAt_metricChristoffel (smooth y hy) (inv y hy)).of_le
          (by simp)).contDiffWithinAt
      ht := fun y hy => (lc y hy).2
      basis := fun y hy => spatialFrame_exists (sym y) (chart_positive hp a hy) }

def sourceOfMetric (hg : IsSmoothRiemannianMetric E g) (x : X) :
    Source E (Fin (Module.finrank ℝ E)) :=
  chartSource hg.1 hg.2.1 (metricInChart_smooth hg) x

/-- The target chart uses the same pullback and Levi-Civita symbols as
the Jacobi comparison theorem. The only change in the curvature pairing
is the order of the two arguments of the symmetric metric. -/
def targetOfNPC (hn : Hadamard.NPC g) (x : X) :
    TargetChart X E (Fin (Module.finrank ℝ E)) x := by
  let S := chartSource hn.symm hn.pos hn.smooth x
  let c := chartAt E x
  refine
    { d := c
      center := mem_chart_source E x
      h := metricInChart g x
      Λ := metricChristoffel (metricInChart g x)
      metric := fun z hz => ⟨S.hg.contDiffAt (S.ho.mem_nhds hz),S.hc z hz,S.hs z hz⟩
      hd := fun z hz => (S.hd.contDiffAt (S.ho.mem_nhds hz)).differentiableAt (by simp)
      torsion := S.ht
      basis := S.basis
      nonpositive := ?_ }
  intro z hz v w
  have hv := hn.curv x (c.symm z) (c.map_target hz) v w
  rw [c.right_inv hz] at hv
  change S.g z v (curvature S.Γ z v w w) ≤ 0
  rw [S.hs z hz]
  exact hv

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
