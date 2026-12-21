import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanHorizontalCurvature
import NonlinearBKNMorphism.Analysis.HarmonicMaps.RiemannianJacobiComparison

noncomputable section
open Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
set_option maxHeartbeats 2400000

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]
  (S : Subgroup G) [ChartedSpace X S] [LieGroup 𝓘(ℝ,X) ∞ S]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


private theorem smoothInCharts (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (D F : Type*) [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace D M] [ChartedSpace F N] (f : M → N) (x : M)
    (hf : ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,F) ∞ f x) :
    ContDiffAt 𝕜 ∞ (fun z : D => chartAt F (f x) (f ((chartAt D x).symm z)))
      (chartAt D x x) := by
  rw [contMDiffAt_iff] at hf
  exact hf.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)

private theorem realLeftTranslation (g : G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => g * y) := by
  have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => g) := contMDiff_const
  have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => y) := contMDiff_id
  have h := a.mul b
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨(h y).continuousAt,?_⟩
  exact ((smoothInCharts ℂ E E (fun z : G => g * z) y (h y)).restrict_scalars ℝ).contDiffWithinAt


local notation "πS" => (QuotientGroup.mk : G → G ⧸ S)
local notation "u₀" => unitCoord E G

/-- Coordinates of the quotient map in a single fixed chart. -/
def pos (a : G ⧸ S) (g : G) : W := chartAt W a (πS g)

/-- The translated imaginary frame in that chart. -/
def A (a : G ⧸ S) (x : X) (g : G) : W :=
  horizontal X E S (pos S W a) g x

variable (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))

include hπ in
lemma pos_smooth (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) :
    ContDiffAt ℝ ∞ (germ E (pos S W a) g) u₀ := by
  let c := chartAt W (πS g)
  let e := chartAt E (1 : G)
  have hm := mem_chart_source W (πS g)
  have h := contDiffAt_chartTransition hm ha
  have ht := smoothInCharts ℝ E W (fun y : G => πS (g * y)) 1
    ((hπ.comp (realLeftTranslation E g)) 1)
  rw [mul_one] at ht
  have he : e.symm u₀ = 1 := e.left_inv (mem_chart_source E _)
  have ho : germ E (pos S W (πS g)) g u₀ = c (πS g) := by
    change c (πS (g * e.symm u₀)) = _
    rw [he,mul_one]
  have H : ContDiffAt ℝ ∞ (germ E (pos S W (πS g)) g) u₀ := ht
  have HH : Tendsto (fun z => πS (g * e.symm z)) (𝓝 u₀) (𝓝 (πS g)) := by
    have h₁ := ((hπ.comp (realLeftTranslation E g)) 1).continuousAt.tendsto
    have h₂ := (e.symm.continuousAt (e.map_source (mem_chart_source E (1 : G)))).tendsto
    rw [e.left_inv (mem_chart_source E (1 : G))] at h₂
    simp only [Function.comp_apply,mul_one] at h₁
    exact h₁.comp h₂
  rw [← show germ E (pos S W (πS g)) g u₀ = chartAt W (πS g) (πS g) from ho] at h
  apply (h.comp u₀ H).congr_of_eventuallyEq
  filter_upwards [HH (c.open_source.mem_nhds hm)] with z hz
  change chartAt W a (πS (g * e.symm z)) = chartAt W a (c.symm (c (πS (g * e.symm z))))
  rw [c.left_inv hz]

omit [LieGroup 𝓘(ℝ,X) ∞ S] in
include hπ in
lemma A_eq (a : G ⧸ S) (x : X) (g : G) (ha : πS g ∈ (chartAt W a).source) :
    A X E S W a x g =
      tangentCoordChange 𝓘(ℝ,W) (πS g) a (πS g) (quotientFrame X E S W g x) := by
  let e := chartAt E (1 : G)
  let c := chartAt W (πS g)
  have hm := mem_chart_source W (πS g)
  have h := chartChange_hasFDerivAt hm ha
  have he : e.symm u₀ = 1 := e.left_inv (mem_chart_source E _)
  have ho : germ E (pos S W (πS g)) g u₀ = c (πS g) := by
    change c (πS (g * e.symm u₀)) = _
    rw [he,mul_one]
  have hec : Tendsto e.symm (𝓝 u₀) (𝓝 (1 : G)) := by
    have ht := (e.symm.continuousAt (e.map_source (mem_chart_source E (1 : G)))).tendsto
    rw [e.left_inv (mem_chart_source E (1 : G))] at ht
    exact ht
  have ht : Tendsto (fun z => πS (g * e.symm z)) (𝓝 u₀) (𝓝 (πS g)) := by
    have t := ((hπ.comp (realLeftTranslation E g)) 1).continuousAt.tendsto
    simp only [Function.comp_apply,mul_one] at t
    exact t.comp hec
  rw [← show germ E (pos S W (πS g)) g u₀ = chartAt W (πS g) (πS g) from ho] at h
  have hd := h.comp u₀ ((pos_smooth E S W hπ (πS g) g hm).differentiableAt
    (by decide)).hasFDerivAt
  have hq : germ E (pos S W a) g =ᶠ[𝓝 u₀]
      ((chartAt W a) ∘ c.symm) ∘ germ E (pos S W (πS g)) g := by
    filter_upwards [ht (c.open_source.mem_nhds hm)] with z hz
    change chartAt W a (πS (g * e.symm z)) = chartAt W a (c.symm (c (πS (g * e.symm z))))
    rw [c.left_inv hz]
  exact congrArg (fun L : E →L[ℝ] W => L (Complex.I • differential X E S.subtype x))
    (hd.congr_of_eventuallyEq hq).fderiv

variable [IsTopologicalGroup G]

lemma along_smooth (f : G → F) (g : G)
    (hf : ContDiffAt ℝ ∞ (germ E f g) u₀) (u : E) :
    ContDiffAt ℝ ∞ (germ E (fun h => along E f h u) g) u₀ := by
  let e := chartAt E (1 : G)
  let a := unitCoord E G
  have he : (1 : G) ∈ e.source := mem_chart_source E _
  have ea : e.symm a = 1 := e.left_inv he
  have et : a ∈ e.target := e.map_source he
  have h₁ : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have h₂ : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have hm : ContDiffAt ℂ ∞ (mulCoord e) (a,a) :=
    pairCoordinates ℂ E (fun p : G × G => p.1 * p.2) (h₁.mul h₂) 1 1 1 (one_mul _)
  let φ := fun (x z : E) => f (g * e.symm x * e.symm z)
  have hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (a,a) := by
    have h0 : mulCoord e (a,a) = a := by
      change e (e.symm a * e.symm a) = a
      rw [ea,one_mul]
      rfl
    have hd : ContDiffAt ℝ ∞ (germ E f g) (mulCoord e (a,a)) := by rw [h0]; exact hf
    apply (hd.comp (a,a) (hm.restrict_scalars ℝ)).congr_of_eventuallyEq
    have hpair : ContinuousAt (fun t : E × E => e.symm t.1 * e.symm t.2) (a,a) :=
      ((e.symm.continuousAt et).comp (f := Prod.fst) continuousAt_fst).mul
        ((e.symm.continuousAt et).comp (f := Prod.snd) continuousAt_snd)
    have hp : (fun t : E × E => e.symm t.1 * e.symm t.2) (a,a) ∈ e.source := by
      simp only [ea,one_mul]
      exact he
    filter_upwards [hpair (e.open_source.mem_nhds hp)] with z hz
    change f (g * e.symm z.1 * e.symm z.2) =
        f (g * e.symm (e (e.symm z.1 * e.symm z.2)))
    rw [e.left_inv hz,mul_assoc]
  have hD : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (φ z) a) a := by
    apply ContDiffAt.fderiv (f := φ) (g := fun _ : E => a)
    · exact hφ
    · exact contDiffAt_const
    · decide
  exact hD.clm_apply (contDiffAt_const (c := u))

omit [LieGroup 𝓘(ℝ,X) ∞ S] in
include hπ in
lemma A_smooth (a : G ⧸ S) (x : X) (g : G) (ha : πS g ∈ (chartAt W a).source) :
    ContDiffAt ℝ ∞ (germ E (A X E S W a x) g) u₀ :=
  along_smooth E (pos S W a) g (pos_smooth E S W hπ a g ha)
    (Complex.I • differential X E S.subtype x)


omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [LieGroup 𝓘(ℂ,E) ∞ G]
  [LieGroup 𝓘(ℝ,X) ∞ S] [IsTopologicalGroup G] in
private lemma verticalCalc
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (f : G → F) (g : G) (hf : DifferentiableAt ℝ (germ E f g) (unitCoord E G)) :
    HasFDerivAt (fun z => f (g * ((chartAt X (1 : S)).symm z : G)))
      ((fderiv ℝ (germ E f g) (unitCoord E G)).comp (differential X E S.subtype))
      (unitCoord X S) := by
  let c := chartAt X (1 : S)
  let e := chartAt E (1 : G)
  let a := unitCoord X S
  let b := unitCoord E G
  let j := differential X E S.subtype
  let φ := coordMap X E S.subtype
  have hp : φ a = b := by
    change e (S.subtype (c.symm (c 1))) = e 1
    rw [c.left_inv (mem_chart_source X (1 : S)),map_one]
  have hj : HasFDerivAt φ j a := by
    have d := hi 1
    rw [contMDiffAt_iff] at d
    have h := d.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z,rfl⟩)
    change ContDiffAt ℝ ∞ (fun z : X => chartAt E (S.subtype 1)
      (S.subtype (c.symm z))) a at h
    rw [map_one] at h
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have hd : HasFDerivAt (germ E f g) (fderiv ℝ (germ E f g) b) (φ a) := by
    rw [hp]
    exact hf.hasFDerivAt
  refine (hd.comp a hj).congr_of_eventuallyEq ?_
  have ha : a ∈ c.target := c.map_source (mem_chart_source X (1 : S))
  have ht : Tendsto (fun z => S.subtype (c.symm z)) (𝓝 a) (𝓝 (1 : G)) := by
    have h := (hi.continuous.continuousAt.comp (c.symm.continuousAt ha)).tendsto
    simp only [Function.comp_apply] at h
    rw [show c.symm a = 1 from c.left_inv (mem_chart_source X (1 : S)),map_one] at h
    exact h
  filter_upwards [ht (e.open_source.mem_nhds (mem_chart_source E (1 : G)))] with z hz
  change f (g * S.subtype (c.symm z)) = f (g * e.symm (e (S.subtype (c.symm z))))
  rw [e.left_inv hz]

omit [IsTopologicalGroup G] in
include hπ in
lemma A_shift (a : G ⧸ S) (x : X) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype) (k : S) :
    A X E S W a x (g * (k : G)) = A X E S W a (realAd X k x) g := by
  have hh : πS (g * (k : G)) = πS g := by
    symm
    rw [QuotientGroup.eq,inv_mul_cancel_left]
    exact k.property
  rw [A_eq X E S W hπ _ _ _ (hh.symm ▸ ha), A_eq X E S W hπ _ _ _ ha,
    quotientFrame_mul X E S W hi hπ,hh]

include hπ in
lemma A_vertical (a : G ⧸ S) (x y : X) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype) :
    along E (A X E S W a y) g (differential X E S.subtype x) =
      A X E S W a (tangentBracket ℝ X S x y) g := by
  let c := chartAt X (1 : S)
  let L := (tangentCoordChange 𝓘(ℝ,W) (πS g) a (πS g)).comp (quotientFrame X E S W g)
  have h := verticalCalc X E S hi (A X E S W a y) g
    ((A_smooth X E S W hπ a y g ha).differentiableAt (by decide))
  have he : (fun z => A X E S W a y (g * (c.symm z : G))) =
      fun z => L (adjointCoord ℝ X S z y) := by
    funext z
    rw [A_shift X E S W hπ a y g ha hi (c.symm z), A_eq X E S W hπ a _ g ha]
    rfl
  have H := L.hasFDerivAt.comp (unitCoord X S)
    (evaluationDerivative (chartAdjointDerivative X S) y)
  rw [show c = chartAt X (1 : S) from rfl] at he
  rw [he] at h
  rw [A_eq X E S W hπ a _ g ha]
  exact congrArg (fun P : X →L[ℝ] W => P x) (h.unique H)

variable [FiniteDimensional ℂ E]

include hπ in
theorem frame_torsion
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) (x y : X) :
    horizontal X E S (A X E S W a y) g x = horizontal X E S (A X E S W a x) g y :=
  sub_eq_zero.mp (torsion_free X E S hi (chartAt W a) g
    ((pos_smooth E S W hπ a g ha).of_le (by decide)) x y)

include hπ in
theorem frame_commutator
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) (x y z : X) :
    curvatureOp X E S (A X E S W a z) g x y =
      -A X E S W a (frameCurvature X S x y z) g := by
  rw [horizontal_commutator X E S hi _ g
    ((A_smooth X E S W hπ a z g ha).of_le (by decide)),
    A_vertical X E S W hπ _ _ _ _ ha hi,frameCurvature_eq]


omit [LieGroup 𝓘(ℂ,E) ∞ G] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [IsTopologicalGroup G]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma germ_center (f : G → F) (g : G) : germ E f g u₀ = f g := by
  have e : (chartAt E (1 : G)).symm u₀ = 1 :=
    (chartAt E (1 : G)).left_inv (mem_chart_source E _)
  unfold germ
  rw [e,mul_one]

/- Horizontal derivative of a tensor contracted on two moving vectors. -/
omit [LieGroup 𝓘(ℝ,X) ∞ S] [FiniteDimensional ℂ E] in
include hπ in
theorem frame_pair (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (x y z : X) (B : W → W →L[ℝ] W →L[ℝ] F)
    (hb : DifferentiableAt ℝ B (pos S W a g)) :
    let C := A X E S W a
    let t := pos S W a
    let H := fun (v w : X) => horizontal X E S (C w) g v
    horizontal X E S (fun b => B (t b) (C y b) (C z b)) g x =
      fderiv ℝ B (t g) (C x g) (C y g) (C z g) +
      B (t g) (H x y) (C z g) + B (t g) (C y g) (H x z) := by
  let C := A X E S W a
  let t := pos S W a
  have dx := ((pos_smooth E S W hπ a g ha).differentiableAt (by decide)).hasFDerivAt
  have dy := ((A_smooth X E S W hπ a y g ha).differentiableAt (by decide)).hasFDerivAt
  have dz := ((A_smooth X E S W hπ a z g ha).differentiableAt (by decide)).hasFDerivAt
  have hb' : HasFDerivAt B (fderiv ℝ B (t g)) (germ E t g u₀) := by
    rw [germ_center E t g]
    exact hb.hasFDerivAt
  have db := ((hb'.comp u₀ dx).clm_apply dy).clm_apply dz
  have hval := congrArg (fun L : E →L[ℝ] F => L (Complex.I • differential X E S.subtype x))
    db.fderiv
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, germ_center] at hval
  dsimp only
  rw [add_comm (_ + _) _,add_comm (fderiv ℝ B _ _ _ _) _]
  exact hval

omit [FiniteDimensional ℂ E] [IsTopologicalGroup G] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)] in
include hπ in
lemma eventually_chart (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) :
    ∀ᶠ z in 𝓝 u₀, πS (g * (chartAt E (1 : G)).symm z) ∈ (chartAt W a).source := by
  let e := chartAt E (1 : G)
  have ht : Tendsto (fun z => πS (g * e.symm z)) (𝓝 u₀) (𝓝 (πS g)) := by
    have h₁ := ((hπ.comp (realLeftTranslation E g)) 1).continuousAt.tendsto
    have h₂ := (e.symm.continuousAt (e.map_source (mem_chart_source E (1 : G)))).tendsto
    rw [e.left_inv (mem_chart_source E (1 : G))] at h₂
    simp only [Function.comp_apply,mul_one] at h₁
    exact h₁.comp h₂
  exact ht.eventually ((chartAt W a).open_source.mem_nhds ha)

variable (hs : SmoothQuotientSections E S W)
  (h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ)
  (hinv : ∀ (b : G) (q : G ⧸ S) (v w : W),
        h (b • q)
          (chartDifferential W W (fun p : G ⧸ S => b • p) q v)
          (chartDifferential W W (fun p : G ⧸ S => b • p) q w) = h q v w)

omit [LieGroup 𝓘(ℝ,X) ∞ S] [FiniteDimensional ℂ E] [IsTopologicalGroup G] in
include hπ in
lemma A_pair (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) (x y : X) :
    metricInChart h a (pos S W a g) (A X E S W a x g) (A X E S W a y g) =
      h (πS g) (quotientFrame X E S W g x) (quotientFrame X E S W g y) := by
  unfold pos
  rw [metricInChart_apply h ha,A_eq X E S W hπ _ _ _ ha,A_eq X E S W hπ _ _ _ ha,
    chartTransition_leftInverse (mem_chart_source W (πS g)) ha,
    chartTransition_leftInverse (mem_chart_source W (πS g)) ha]

omit [FiniteDimensional ℂ E] [IsTopologicalGroup G] [LieGroup 𝓘(ℝ,X) ∞ S] in
include hπ hs hinv in
lemma frame_pair_zero (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (x y z : X) :
    horizontal X E S (fun b => metricInChart h a (pos S W a b)
      (A X E S W a y b) (A X E S W a z b)) g x = 0 := by
  let J := quotientFrame X E S W
  let b := h (πS 1) (J 1 y) (J 1 z)
  have he : germ E (fun u => metricInChart h a (pos S W a u)
      (A X E S W a y u) (A X E S W a z u)) g =ᶠ[𝓝 u₀] fun _ => b := by
    filter_upwards [eventually_chart E S W hπ a g ha] with s hs'
    let w := g * (chartAt E (1 : G)).symm s
    rw [germ,A_pair X E S W hπ h a w hs']
    have H := hinv w (πS 1) (J 1 y) (J 1 z)
    rw [show w • (πS 1) = πS w from congrArg πS (mul_one w),
      quotientFrame_translate X E S W hπ hs w 1 y,
      quotientFrame_translate X E S W hπ hs w 1 z,mul_one] at H
    exact H
  unfold horizontal along
  rw [he.fderiv_eq, (hasFDerivAt_const b u₀ (𝕜 := ℝ)).fderiv]
  rfl


variable (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
  (hJ : ∀ g : G, Function.Bijective (translatedFrame X E S W g))
  (hm : IsSmoothRiemannianMetric W h)
  (hsm : ∀ a r : G ⧸ S, r ∈ (chartAt W a).source →
      ContDiffAt ℝ ∞ (metricInChart h a) (chartAt W a r))
  [FiniteDimensional ℝ W]

omit [LieGroup 𝓘(ℝ,X) ∞ S] [IsTopologicalGroup G] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ W] in
include hπ hs hJ in
lemma A_surj (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) :
    Function.Surjective (fun x => A X E S W a x g) := by
  intro u
  obtain ⟨x,hx⟩ := (hJ g).2 (tangentCoordChange 𝓘(ℝ,W) a (πS g) (πS g) u)
  refine ⟨x,?_⟩
  change A X E S W a x g = u
  rw [A_eq X E S W hπ _ _ _ ha,quotientFrame_eq_translatedFrame X E S W hπ hs, hx]
  exact chartTransition_leftInverse ha (mem_chart_source W _) _

include hπ hs hi hJ hm hsm hinv in
/-- In any actual quotient chart the frame satisfies the Levi-Civita
parallel transport equation in every horizontal direction. -/
theorem horizontal_A (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source) (x y : X) :
    horizontal X E S (A X E S W a y) g x =
      -metricChristoffel (metricInChart h a) (pos S W a g)
        (A X E S W a x g) (A X E S W a y g) := by
  let C := fun x => A X E S W a x g
  let H := fun x y => horizontal X E S (A X E S W a y) g x
  let B := metricInChart h a
  let t := pos S W a g
  have sym (u v : W) : B t u v = B t v u := by
    rw [show t = chartAt W a (πS g) from rfl]
    unfold B
    rw [metricInChart_apply h ha,metricInChart_apply h ha]
    exact hm.1 _ _ _
  have d (i j k : X) :
      0 = fderiv ℝ B t (C i) (C j) (C k) +
        B t (H i j) (C k) + B t (C j) (H i k) := by
    have hh := frame_pair X E S W hπ a g ha i j k B
      ((hsm a _ ha).differentiableAt (by decide))
    dsimp only at hh
    rw [frame_pair_zero X E S W hπ hs h hinv a g ha i j k] at hh
    exact hh
  have hΓ : IsMetricChristoffelAt B (metricChristoffel B) t :=
    isMetricChristoffelAt_metricChristoffel (metricInChart_isInvertible h hm.2.1 ha)
  apply metricInChart_injective h hm.2.1 ha
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := A_surj X E S W hπ hs hJ a g ha v
  change B t (H x y) (C z) = B t (-metricChristoffel B t (C x) (C y)) (C z)
  rw [map_neg,neg_apply,hΓ]
  have Hsym (i j : X) : H i j = H j i :=
    frame_torsion X E S W hπ hi a g ha i j
  have p := d x y z
  have q := d y x z
  have r := d z x y
  rw [sym (C y) (H x z)] at p
  rw [Hsym y x,sym (C x) (H y z)] at q
  rw [Hsym z x,Hsym z y,sym (C x) (H y z)] at r
  linarith only [p,q,r]


include hπ hs hi hJ hm hsm hinv in
theorem horizontal_twice (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (x y z : X) :
    let C := A X E S W a
    let t := pos S W a
    let H := fun (v w : X) => horizontal X E S (C w) g v
    let Γ := metricChristoffel (metricInChart h a)
    horizontal X E S (fun b => horizontal X E S (C z) b y) g x =
      -(fderiv ℝ Γ (t g) (C x g) (C y g) (C z g) +
      Γ (t g) (H x y) (C z g) + Γ (t g) (C y g) (H x z)) := by
  let C := A X E S W a
  let t := pos S W a
  let Γ := metricChristoffel (metricInChart h a)
  let D := fun b => Γ (t b) (C y b) (C z b)
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hd : DifferentiableAt ℝ Γ (t g) :=
    (contDiffAt_metricChristoffel (hsm a _ ha) (metricInChart_isInvertible h hm.2.1 ha)
      ).differentiableAt (by decide)
  have he : germ E (fun b => horizontal X E S (C z) b y) g =ᶠ[𝓝 u₀]
      fun w => -germ E D g w := by
    filter_upwards [eventually_chart E S W hπ a g ha] with w hw
    exact horizontal_A X E S W hπ hs h hinv hi hJ hm hsm a _ hw y z
  dsimp only
  rw [← frame_pair X E S W hπ a g ha x y z Γ hd]
  change fderiv ℝ (germ E (fun b => horizontal X E S (C z) b y) g) u₀
    (Complex.I • differential X E S.subtype x) =
    -(fderiv ℝ (germ E D g) u₀ (Complex.I • differential X E S.subtype x))
  rw [he.fderiv_eq,fderiv_fun_neg]
  rfl

include hπ hs hi hJ hm hsm hinv in
/-- Curvature in the original Christoffel symbols via the bracket
of horizontal lifts. The sign comes from the vertical isotropy action. -/
theorem radial_curvature (a : G ⧸ S) (g : G) (ha : πS g ∈ (chartAt W a).source)
    (x y : X) :
    radialCurvatureInChart (metricChristoffel (metricInChart h a))
        (pos S W a g) (A X E S W a x g) (A X E S W a y g) =
      A X E S W a (frameCurvature X S x y y) g := by
  have eq := frame_commutator X E S W hπ hi a g ha x y y
  unfold curvatureOp at eq
  have H (i j : X) := horizontal_twice X E S W hπ hs h hinv hi hJ hm hsm a g ha i j y
  dsimp only at H
  rw [H x y,H y x,frame_torsion X E S W hπ hi a g ha y x,
    horizontal_A X E S W hπ hs h hinv hi hJ hm hsm a g ha x y,
    horizontal_A X E S W hπ hs h hinv hi hJ hm hsm a g ha y y,
    map_neg,map_neg] at eq
  apply neg_injective
  rw [← eq]
  unfold radialCurvatureInChart
  simp only [map_neg,neg_apply]
  abel

include hπ hs hi hJ hm hsm hinv in
theorem npc_of_horizontal
    (hn : ∀ (g : G) (x y : X), h (πS g)
      (translatedFrame X E S W g (frameCurvature X S x y y))
      (translatedFrame X E S W g x) ≤ 0) :
    Hadamard.NPC h := by
  refine ⟨hm.1,hm.2.1,hsm,?_⟩
  intro a r ha j u
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨x,rfl⟩ := A_surj X E S W hπ hs hJ a g ha j
  obtain ⟨y,rfl⟩ := A_surj X E S W hπ hs hJ a g ha u
  change metricInChart h a (pos S W a g)
    (radialCurvatureInChart (metricChristoffel (metricInChart h a))
      (pos S W a g) (A X E S W a x g) (A X E S W a y g))
      (A X E S W a x g) ≤ 0
  rw [radial_curvature X E S W hπ hs h hinv hi hJ hm hsm a g ha x y,
    A_pair X E S W hπ h a g ha,quotientFrame_eq_translatedFrame X E S W hπ hs g]
  exact hn g x y

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
