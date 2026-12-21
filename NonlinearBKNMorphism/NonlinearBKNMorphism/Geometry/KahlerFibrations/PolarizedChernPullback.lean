import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricRescale
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveDistributionalLimit

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]
  {ι : Type*} {H : LineAtlas n Y ι} {om : Forms n Y}
  {k : Bihol n Y} {L : ι → ι → Y → ℂ}

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma moved_coordinate (k : Bihol n Y) (d : Patch n Y) {y : Y}
    (hy : y ∈ chartSet d) :
    k.e y ∈ chartSet (move k d) ∧ reader (move k d) (k.e y) = reader d y := by
  have h := readSpec d hy
  have hm : k.e y ∈ chartSet (move k d) :=
    ⟨reader d y,h.1,congrArg k.e h.2.1⟩
  have hu := readSpec (move k d) hm
  have he : d.param (reader (move k d) (k.e y)) = y := k.e.injective hu.2.1
  obtain ⟨r,hr⟩ := d.inverse
  exact ⟨hm,(hr _ hu.1).1.symm.trans ((congrArg r (he.trans h.2.1.symm)).trans (hr _ h.1).1)⟩

/-- Postcomposing a parametrization by k gives the local coefficients
of the pullback. The transition functions agree on the overlaps. -/
private lemma pull_covector (k : Bihol n Y) {a : OneForm n Y} (ha : SmoothCovectorField a) :
    SmoothCovectorField (fun c => a (move k c)) := by
  refine ⟨fun c _ x hx => ha.1 _ (allPatchesSmooth (move k c)) x hx,?_⟩
  intro c d _ _ x hx hy v
  have he : changeParam (move k c) (move k d) =ᶠ[𝓝 x] changeParam c d := by
    filter_upwards [(c.hol x hx).continuousAt (d.openImage.mem_nhds hy)] with z hz
    exact (moved_coordinate k d hz).2
  have ht := ha.2 (move k c) (move k d) (allPatchesSmooth _) (allPatchesSmooth _)
    x hx (moved_coordinate k d hy).1 v
  rw [he.self_of_nhds,he.fderiv_eq] at ht
  exact ht

/-- In source frame i and target frame j the pullback weight is
fⱼ ∘ k − log |Lᵢⱼ| / π. The logarithmic correction is pluriharmonic. -/
private theorem pull_metric_weights {f : ι → Y → ℝ} (hf : Metric H f)
    (hL : HolLift H k L) :
    ∃ g, Metric H g ∧ ∀ i j (c : Patch n Y) x, x ∈ c.dom →
      c.param x ∈ H.U i → k.e (c.param x) ∈ H.U j → ∀ v w,
      ddc (g i) c x v w = ddc (f j) (move k c) x v w := by
  obtain ⟨r,hr⟩ := global_defect hf hL
  have hs := defect_smooth hf hL hr
  refine ⟨fun i => f i + r,⟨fun i c x hx hi =>
    (hf.1 i c x hx hi).add ((hs.2 c).contDiffAt (c.openDom.mem_nhds hx)),?_⟩,?_⟩
  · intro i j y hi hj
    simp only [Pi.add_apply,hf.2 i j y hi hj]
    ring
  · intro i j c x hx hi hj v w
    have hl := hL.2.1 i j c x hx hi hj
    have hn : (L i j ∘ c.param) x ≠ 0 := hL.1 i j _ hi hj
    have ht : (f i + r) ∘ c.param =ᶠ[𝓝 x]
        (f j ∘ (move k c).param - height ∘ (L i j ∘ c.param)) := by
      filter_upwards [defect_chart hr c hx i j hi hj] with z hz
      change r (c.param z) = f j (k.e (c.param z)) - f i (c.param z) -
        height (L i j (c.param z)) at hz
      change f i (c.param z) + r (c.param z) =
        f j (k.e (c.param z)) - height (L i j (c.param z))
      rw [hz]
      ring
    refine (curvature_germ ht v w).trans ?_
    rw [curvature_sub (hf.1 j (move k c) x hx hj) (height_phase_germ hl hn).1,
      height_flat hl hn,sub_zero]
    rfl

/-- A holomorphic lift to the same line bundle preserves the real first
Chern class, including the exact two-form in a de Rham representative. -/
theorem inChernClass_pull (hH : InChernClass H om) (hk : ∃ L, HolLift H k L) :
    InChernClass H (pull k om) := by
  obtain ⟨f,a,hf,ha,he⟩ := hH
  obtain ⟨L,hL⟩ := hk
  obtain ⟨g,hg,hd⟩ := pull_metric_weights hf hL
  refine ⟨g,fun c => a (move k c),hg,pull_covector k ha,?_⟩
  intro i c x hx hi v w
  obtain ⟨j,hj⟩ := H.cover (k.e (c.param x))
  rw [hd i j c x hx hi hj]
  exact he j (move k c) x hx hj v w

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
