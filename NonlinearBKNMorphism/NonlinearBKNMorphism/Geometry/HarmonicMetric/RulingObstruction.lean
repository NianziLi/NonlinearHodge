import NonlinearBKNMorphism.Geometry.HarmonicMetric.RulingInvolution

/-!
# A local obstruction to continuous cscK choice in a family of ruled surfaces

On each punctured slice, assume the ordinary diagonal torus describes
the connected polarized automorphism group. The two patches are read
in the elementary modification frame (e₊,e₋) and (t e₊,0). No continuity
of the diagonalizing frame is required at zero.

The conclusion concerns even continuity of the metric in two patches
at two points of the central fiber. It does not require differentiable
dependence of any automorphism on the parameter.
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


/-- Fixed surface data. The surfaces and groups can vary with t. -/
structure Surface where
  Y : Type
  [top : TopologicalSpace Y]
  [charted : ChartedSpace (Coord 2) Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  [smooth : IsManifold 𝓘(ℂ,Coord 2) ∞ Y]
  [compact : CompactSpace Y]
  [t2 : T2Space Y]
  ι : Type
  L : LineAtlas 2 Y ι
  p : Patch 2 Y
  q : Patch 2 Y

attribute [instance] Surface.top Surface.charted Surface.meas Surface.borel
  Surface.smooth Surface.compact Surface.t2

namespace Surface

def Csc (F : Surface) (om : Forms 2 F.Y) : Prop :=
  Kahler om ∧ InChernClass F.L om ∧
    ∃ r : ℝ, ∀ p : Patch 2 F.Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r

/-- The sign action in the splitting, with projective coordinates in
the modified frame. The group parameter is normalized to have period 2. -/
structure Split (F : Surface) (t : ℝ) where
  G : ComplexManifold.{0}
  [group : Group G.carrier]
  [lie : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  A : PolarizedAction F.L (complexFrame G)
  χ : ℂ → G.carrier
  zero : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  period : χ 2 = 1
  cont : Continuous χ
  onto : ∀ g ∈ connectedComponent (1 : G.carrier), ∃ a, χ a = g
  raw : ℂ → ℂ → ℂ → F.Y
  scale : ∀ z a b k : ℂ, k ≠ 0 → raw z (k*a) (k*b) = raw z a b
  sign : ∀ z a b, (A.act (χ 1)).e (raw z a b) = raw z a (-b)
  source : ∀ x ∈ F.p.dom, F.p.param x = raw (x 0) (x 1 + t) (x 1)
  target : ∀ x ∈ F.q.dom, F.q.param x = raw (x 0) (1 + t * x 1) 1
  hp : point t ∈ F.p.dom
  hq : 0 ∈ F.q.dom

attribute [instance] Split.group Split.lie

namespace Split

variable {F : Surface} {t : ℝ} (D : Split F t)

theorem germ (ht : t ≠ 0) :
    ∀ᶠ x in 𝓝 (point t), (D.A.act (D.χ 1)).e (F.p.param x) = F.q.param (flip t x) := by
  have h₀ : point t 1 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht)) (by norm_num)
  have h₁ : flip t (point t) ∈ F.q.dom := by rw [flip_point ht]; exact D.hq
  have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  filter_upwards [F.p.openDom.eventually_mem D.hp,
    (flip_hol ht).continuousAt.eventually (F.q.openDom.eventually_mem h₁),
    (continuous_apply (1 : Fin 2)).continuousAt.eventually_ne h₀] with x hx hy hn
  rw [D.source x hx,D.sign,D.target _ hy]
  change D.raw (x 0) (x 1 + t) (-(x 1)) =
    D.raw (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1
  rw [← D.scale (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1 (-(x 1)) (neg_ne_zero.mpr hn),
    mul_one]
  congr 1
  field_simp
  ring

include D in
theorem forced {om : Forms 2 F.Y} (hc : F.Csc om) (ht : t ≠ 0) :
    t^4 * om F.p (point t) axis (Complex.I • axis) =
      16 * om F.q 0 axis (Complex.I • axis) := by
  have hz : D.χ 1 * D.χ 1 = 1 := by rw [← D.add,one_add_one_eq_two,D.period]
  have h₀ : D.χ 1 ∈ connectedComponent (1 : D.G.carrier) := by
    have h := D.cont.image_connectedComponent_subset 0
    rw [D.zero] at h
    exact h ⟨1,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,rfl⟩
  have hZ : ∀ g ∈ connectedComponent (1 : D.G.carrier), g * D.χ 1 = D.χ 1 * g := by
    intro g hg
    obtain ⟨a,rfl⟩ := D.onto g hg
    rw [← D.add,← D.add,add_comm]
  exact norm_relation D.A hc.1 hc.2.1 hc.2.2 (D.χ 1) hz h₀ hZ ht F.p F.q
    D.hp D.hq (D.germ ht)

end Split
end Surface

theorem no_continuous_choice (F : ℝ → Surface) (om : ∀ t, Forms 2 (F t).Y)
    (split : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Nonempty ((F t).Split t))
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).Csc (om t)) (hq : 0 ∈ (F 0).q.dom)
    (hp : ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (F z.1).p z.2) (0,0))
    (hr : ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (F z.1).q z.2) (0,0)) :
    False := by
  let f := fun t => om t (F t).p (point t) axis (Complex.I • axis)
  let g := fun t => om t (F t).q 0 axis (Complex.I • axis)
  have ht : Continuous (fun t : ℝ => (t,point t)) := by
    apply continuous_id.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_ofReal.neg.div_const 2
  have hz : point 0 = 0 := by funext i; fin_cases i <;> simp [point]
  have hf : ContinuousAt f 0 := by
    rw [← hz] at hp
    exact ((hp.comp (f := fun t => (t,point t)) ht.continuousAt).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hg : ContinuousAt g 0 := by
    exact ((hr.comp (f := fun t => (t,0)) (continuousAt_id.prodMk_nhds continuousAt_const)).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have eq : (fun t => t^4 * f t) =ᶠ[𝓝[≠] (0:ℝ)] fun t => 16 * g t := by
    filter_upwards [split,hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hs hc' ht'
    exact hs.some.forced hc' ht'
  have h₁ : Tendsto (fun t => t^4 * f t) (𝓝[≠] (0:ℝ)) (𝓝 ((0:ℝ)^4 * f 0)) :=
    ((continuousAt_id.pow 4).mul hf).continuousWithinAt
  have h₂ : Tendsto (fun t => 16 * g t) (𝓝[≠] (0:ℝ)) (𝓝 (16 * g 0)) :=
    (continuousAt_const.mul hg).continuousWithinAt
  have h := tendsto_nhds_unique (h₁.congr' eq) h₂
  have hp₀ : 0 < g 0 :=
    ((hc.self_of_nhds.1.1 (F 0).q).2.2 _ hq).2.2.1 axis
      (by intro he; have e := congrFun he 1; simp [axis] at e)
  linarith

end NonlinearBKNMorphism.Polarized.Jumping
