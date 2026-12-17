import ComplexFiberBundle.Geometry.DolbeaultOperators.VerticalFrameAlgebra

noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
open Set Filter
open scoped Topology ContDiff Manifold BigOperators
open NonlinearHodge.PaperGeometry.ComplexConnections
namespace NzLean.ComplexGeometry
universe u v w
namespace AdaptedLifts

section Coordinates

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

lemma inverse_tendsto (a : OpenPartialHomeomorph Y W) {x : Y}
    (hx : x ∈ a.source) : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
  have h : Tendsto a.symm (𝓝 (a x)) (𝓝 (a.symm (a x))) :=
    a.symm.continuousOn.continuousAt (a.open_target.mem_nhds (a.map_source hx))
  rwa [a.left_inv hx] at h

def transition (a b : OpenPartialHomeomorph Y W) (z : W) : W := b (a.symm z)

end Coordinates

lemma coord_comp {Y Z W : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : Z → W) (f : Y → Z) (y : Y)
    (hg : ContDiffAt ℝ ∞ g (f y)) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (g ∘ f) y :=
  hg.comp y hf

lemma smooth_in_chart {𝕜 E F Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(𝕜,E) ∞ Y]
    (a : OpenPartialHomeomorph Y E)
    (ha : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (fun z : E => a.symm z) a.target)
    {x : Y} (hx : x ∈ a.source) {g : Y → F}
    (hg : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ g x) :
    ContDiffAt 𝕜 ∞ (fun z => g (a.symm z)) (a x) := by
  have hg' : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ g (a.symm (a x)) := by
    rw [a.left_inv hx]
    exact hg
  have hi := ha.contMDiffAt (a.open_target.mem_nhds (a.map_source hx))
  exact contMDiffAt_iff_contDiffAt.mp (hg'.comp (a x) hi)

/-- Adapted coordinates for a complex fiber bundle. Total charts and
inverses are smooth, base charts and inverses are holomorphic, and
fiber changes satisfy the fiberwise Cauchy–Riemann equation. Centers
index a choice from the covering atlas. No tangent splitting is included. -/
structure Atlas (n m : ℕ) {X : Type u} {S : Type v}
    [TopologicalSpace X] [TopologicalSpace S]
    [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S] (f : X → S) where
  t : X → OpenPartialHomeomorph X (TVec n m)
  s : X → OpenPartialHomeomorph S (BVec n)
  center : ∀ x, x ∈ (t x).source
  total_to : ∀ i, ContMDiffOn 𝓘(ℝ,TVec n m) 𝓘(ℝ,TVec n m) ∞
    (fun x : X => t i x) (t i).source
  total_inv : ∀ i, ContMDiffOn 𝓘(ℝ,TVec n m) 𝓘(ℝ,TVec n m) ∞
    (fun z : TVec n m => (t i).symm z) (t i).target
  base_to : ∀ i, ContMDiffOn 𝓘(ℂ,BVec n) 𝓘(ℂ,BVec n) ∞
    (fun y : S => s i y) (s i).source
  base_inv : ∀ i, ContMDiffOn 𝓘(ℂ,BVec n) 𝓘(ℂ,BVec n) ∞
    (fun z : BVec n => (s i).symm z) (s i).target
  adapted : ∀ i x, x ∈ (t i).source →
    f x ∈ (s i).source ∧ (t i x).1 = s i (f x)
  fiber_complex : ∀ i j x, x ∈ (t i).source → x ∈ (t j).source →
    ∀ v : BVec m,
      (fderiv ℝ (transition (t i) (t j)) (t i x) (0,Complex.I • v)).2 =
        Complex.I • (fderiv ℝ (transition (t i) (t j)) (t i x) (0,v)).2

namespace Atlas

variable {n m : ℕ} {X : Type u} {S : Type v}
  [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f)

/-- Coordinate expression of the differential of the original map. -/
def df (x : X) : TVec n m →L[ℝ] BVec n :=
  fderiv ℝ (fun z => G.s x (f ((G.t x).symm z))) (G.t x x)

lemma df_eq (x : X) : G.df x = ContinuousLinearMap.fst ℝ (BVec n) (BVec m) := by
  let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  have he : (fun z => G.s x (f ((G.t x).symm z))) =ᶠ[𝓝 (G.t x x)] ⇑P := by
    filter_upwards [(G.t x).open_target.mem_nhds ((G.t x).map_source (G.center x))]
      with z hz
    exact (G.adapted x _ ((G.t x).map_target hz)).2.symm.trans
      (congrArg Prod.fst ((G.t x).right_inv hz))
  have h : HasFDerivAt P P (G.t x x) := P.hasFDerivAt
  exact (h.congr_of_eventuallyEq he).fderiv

lemma complexified_df (x : X) (z : SplitComplexification (TVec n m)) :
    readReal (projection (pr n m) z) = G.df x (readReal z) := by
  rw [G.df_eq] <;> rfl

/-- Derivative from chart i to chart j at the common point x. -/
def J (i j x : X) : Jacobian n m :=
  fderiv ℝ (transition (G.t i) (G.t j)) (G.t i x)

lemma transition_smooth (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) :
    ContDiffAt ℝ ∞ (transition (G.t i) (G.t j)) (G.t i x) := by
  exact smooth_in_chart (G.t i) (G.total_inv i) hi
    ((G.total_to j).contMDiffAt ((G.t j).open_source.mem_nhds hj))

lemma transition_derivative_smooth (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) :
    ContDiffAt ℝ ∞ (fderiv ℝ (transition (G.t i) (G.t j))) (G.t i x) := by
  exact (G.transition_smooth i j x hi hj).fderiv_right (by simp)

lemma has_J (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) :
    HasFDerivAt (transition (G.t i) (G.t j)) (G.J i j x) (G.t i x) :=
  ((G.transition_smooth i j x hi hj).differentiableAt (by simp)).hasFDerivAt

lemma J_self (i x : X) (hi : x ∈ (G.t i).source) (v : TVec n m) :
    G.J i i x v = v := by
  have he : transition (G.t i) (G.t i) =ᶠ[𝓝 (G.t i x)]
      (fun z : TVec n m => z) := by
    filter_upwards [(G.t i).open_target.mem_nhds ((G.t i).map_source hi)] with z hz
    exact (G.t i).right_inv hz
  have h : HasFDerivAt (fun z : TVec n m => z)
      (ContinuousLinearMap.id ℝ (TVec n m)) (G.t i x) :=
    (ContinuousLinearMap.id ℝ (TVec n m)).hasFDerivAt
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq he).fderiv v

lemma J_chain (i j k x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) (hk : x ∈ (G.t k).source) (v : TVec n m) :
    G.J j k x (G.J i j x v) = G.J i k x v := by
  have h₂ : HasFDerivAt (transition (G.t j) (G.t k)) (G.J j k x)
      (transition (G.t i) (G.t j) (G.t i x)) := by
    change HasFDerivAt _ _ (G.t j ((G.t i).symm (G.t i x)))
    rw [(G.t i).left_inv hi]
    exact G.has_J j k x hj hk
  have hn : ∀ᶠ z in 𝓝 (G.t i x), (G.t i).symm z ∈ (G.t j).source :=
    (inverse_tendsto (G.t i) hi).eventually ((G.t j).open_source.mem_nhds hj)
  have he : transition (G.t i) (G.t k) =ᶠ[𝓝 (G.t i x)]
      (transition (G.t j) (G.t k)) ∘ (transition (G.t i) (G.t j)) := by
    filter_upwards [hn] with z hz
    change G.t k ((G.t i).symm z) =
      G.t k ((G.t j).symm (G.t j ((G.t i).symm z)))
    rw [(G.t j).left_inv hz]
  have h := (h₂.comp (G.t i x) (G.has_J i j x hi hj)).congr_of_eventuallyEq he
  exact DFunLike.congr_fun (h.unique (G.has_J i k x hi hk)) v

/-- Differentiate the adapted projection identity to obtain the upper
row from the derivative of the holomorphic base transition. -/
lemma base_row (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) :
    ∃ L : BVec n →L[ℂ] BVec n, ∀ v, (G.J i j x v).1 = L v.1 := by
  let P := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  let a := G.t i x
  let q := transition (G.s i) (G.s j)
  have hq : ContDiffAt ℂ ∞ q (P a) := by
    change ContDiffAt ℂ ∞ q (G.t i x).1
    rw [(G.adapted i x hi).2]
    exact smooth_in_chart (G.s i) (G.base_inv i) (G.adapted i x hi).1
      ((G.base_to j).contMDiffAt ((G.s j).open_source.mem_nhds
        (G.adapted j x hj).1))
  let L := fderiv ℂ q (P a)
  have hd : HasFDerivAt q (L.restrictScalars ℝ) (P a) :=
    (hq.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hn : ∀ᶠ z in 𝓝 a, (G.t i).symm z ∈ (G.t j).source :=
    (inverse_tendsto (G.t i) hi).eventually ((G.t j).open_source.mem_nhds hj)
  have he : (fun z => P (transition (G.t i) (G.t j) z)) =ᶠ[𝓝 a]
      (fun z => q (P z)) := by
    filter_upwards [(G.t i).open_target.mem_nhds ((G.t i).map_source hi),hn]
      with z hz hz'
    have hzi := (G.t i).map_target hz
    have e := (G.adapted i _ hzi).2
    rw [(G.t i).right_inv hz] at e
    change (G.t j ((G.t i).symm z)).1 = G.s j ((G.s i).symm z.1)
    rw [(G.adapted j _ hz').2,e,(G.s i).left_inv (G.adapted i _ hzi).1]
  have hleft : HasFDerivAt (fun z => P (transition (G.t i) (G.t j) z))
      (P.comp (G.J i j x)) a := P.hasFDerivAt.comp a (G.has_J i j x hi hj)
  have hright : HasFDerivAt (fun z => q (P z)) ((L.restrictScalars ℝ).comp P) a :=
    hd.comp a P.hasFDerivAt
  have e := hleft.unique (hright.congr_of_eventuallyEq he)
  exact ⟨L,fun v => DFunLike.congr_fun e v⟩

lemma blocks (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) : Blocks (G.J i j x) := by
  obtain ⟨L,hL⟩ := G.base_row i j x hi hj
  have hb (b : BVec n) : basePart (G.J i j x) b = L b := hL (b,0)
  have hv (v : BVec m) : (G.J i j x (0,v)).1 = 0 :=
    (hL (0,v)).trans (map_zero L)
  refine ⟨fun v => (hL v).trans (hb v.1).symm,?_,?_⟩
  · intro b
    simp only [hb,map_smul]
  · intro v
    apply Prod.ext
    · change (G.J i j x (0,Complex.I • v)).1 =
        Complex.I • (G.J i j x (0,v)).1
      rw [hv,hv,smul_zero]
    · exact G.fiber_complex i j x hi hj v

/-- The vertical complex coordinates are preserved by adapted tangent
changes, identifying the quotient kernel with the conjugate vertical tangent. -/
lemma vertical_change (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) (c : ℂ) (v : BVec m) :
    (G.J i j x (0,v)).1 = 0 ∧
    G.J i j x (0,c • v) = c • G.J i j x (0,v) :=
  ⟨vertical_first (G.blocks i j x hi hj) v,
    vertical_complex (G.blocks i j x hi hj) c v⟩

/-- A lift is stored in the chart centered at its argument. Its fixed
chart expression uses the tangent transitions in both source and target. -/
def framed (i x : X) (h : Lift n m) : BVec n →ₗ[ℝ] TVec n m :=
  reframe (G.J x i x) (G.J i x x) h

lemma framed_self (x : X) (h : Lift n m) : G.framed x x h = realLift h := by
  apply LinearMap.ext
  intro b
  change G.J x x x (realLift h (G.J x x x (b,0)).1) = realLift h b
  simp only [G.J_self x x (G.center x)]

lemma framed_overlap (i j x : X) (hi : x ∈ (G.t i).source)
    (hj : x ∈ (G.t j).source) (h : Lift n m) (b : BVec n) :
    G.framed j x h b =
      G.J i j x (G.framed i x h (basePart (G.J j i x) b)) := by
  have hb : basePart (G.J i x x) (basePart (G.J j i x) b) = basePart (G.J j x x) b := by
    have he := (G.blocks i x x hi (G.center x)).first (G.J j i x (b,0))
    exact he.symm.trans (congrArg Prod.fst
      (G.J_chain j i x x hj hi (G.center x) (b,0)))
  change G.J x j x (realLift h (basePart (G.J j x x) b)) =
    G.J i j x (G.J x i x
      (realLift h (basePart (G.J i x x) (basePart (G.J j i x) b))))
  rw [hb,G.J_chain x i j x (G.center x) hi hj]

def matrixAt (H : X → Lift n m) (i : X) (z : TVec n m × BVec n) :
    BVec n →ₗ[ℝ] TVec n m :=
  G.framed i ((G.t i).symm z.1) (H ((G.t i).symm z.1))

/-- Joint smoothness in the point and the input tangent in every fixed chart. -/
def SmoothOn (U : Set X) (H : X → Lift n m) : Prop :=
  ∀ i x, x ∈ (G.t i).source → x ∈ U → ∀ b : BVec n,
    ContDiffAt ℝ ∞ (fun z => G.matrixAt H i z z.2) (G.t i x,b)

/-- The real evaluation test is equivalent to smoothness of both
complexified tangent blocks. -/
lemma smoothOn_iff_blocks (U : Set X) (H : X → Lift n m) :
    G.SmoothOn U H ↔
      ∀ i x, x ∈ (G.t i).source → x ∈ U → ∀ b : BVec n,
        ContDiffAt ℝ ∞ (fun z => antiPart (G.matrixAt H i z) z.2) (G.t i x,b) ∧
        ContDiffAt ℝ ∞ (fun z => holPart (G.matrixAt H i z) z.2) (G.t i x,b) := by
  constructor
  · intro h i x hi hu b
    let y := (G.t i x,b)
    have h₁ : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n => z.1) y :=
      contDiff_fst.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n => z.2) y :=
      contDiff_snd.contDiffAt
    have hI : ContDiffAt ℝ ∞ (fun _ : TVec n m × BVec n => Complex.I) y :=
      contDiffAt_const
    have hc : ContDiffAt ℝ ∞ (fun _ : TVec n m × BVec n => (2 : ℝ)⁻¹) y :=
      contDiffAt_const
    have hg : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n =>
        (z.1,Complex.I • z.2)) y := h₁.prodMk (hI.smul h₂)
    have hk : ContDiffAt ℝ ∞ (fun z => G.matrixAt H i z (Complex.I • z.2)) y := by
      have hcomp := coord_comp
        (fun z : TVec n m × BVec n => G.matrixAt H i z z.2)
        (fun z : TVec n m × BVec n => (z.1,Complex.I • z.2)) y
        (h i x hi hu (Complex.I • b)) hg
      exact hcomp
    have hr := h i x hi hu b
    exact ⟨hc.smul (hr.add (hI.smul hk)),hc.smul (hr.sub (hI.smul hk))⟩
  · intro h i x hi hu b
    obtain ⟨hp,hq⟩ := h i x hi hu b
    apply (hp.add hq).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun z => (parts (G.matrixAt H i z) z.2).symm

/-- The (1,0)-vertical coefficient of a quotient operator in a fixed chart. -/
def coeff (d : X → QOp n m) (i x : X) (b : BVec n) : BVec m :=
  (antiPart (G.framed i x (standardLift (d x))) b).2

def SmoothD (d : X → QOp n m) : Prop :=
  ∀ i x, x ∈ (G.t i).source → ∀ b : BVec n,
    ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n =>
      G.coeff d i ((G.t i).symm z.1) z.2) (G.t i x,b)

lemma representative_coeff (d : X → QOp n m) (i x : X)
    (hx : x ∈ (G.t i).source) (h : Lift n m) (hh : Represents (d x) h)
    (b : BVec n) : (antiPart (G.framed i x h) b).2 = G.coeff d i x b :=
  congrArg Prod.snd (reframe_independent (G.J x i x) (G.J i x x)
    (G.blocks x i x (G.center x) hx) (G.blocks i x x hx (G.center x))
    hh (standard_represents (d x)) b)

/-- Smoothness of D is exactly smoothness of its coordinate coefficients
read from every representative of its quotient class. There is no
smoothness requirement on the pointwise auxiliary representative. -/
lemma smoothD_iff_coefficients (d : X → QOp n m) :
    G.SmoothD d ↔ ∀ i, ∃ g : TVec n m × BVec n → BVec m,
      (∀ x, x ∈ (G.t i).source → ∀ b, ContDiffAt ℝ ∞ g (G.t i x,b)) ∧
      ∀ x, x ∈ (G.t i).source → ∀ h : Lift n m, Represents (d x) h →
        ∀ b, (antiPart (G.framed i x h) b).2 = g (G.t i x,b) := by
  constructor
  · intro hd i
    refine ⟨fun z => G.coeff d i ((G.t i).symm z.1) z.2,
      fun x hx b => hd i x hx b,?_⟩
    intro x hx h hh b
    change (antiPart (G.framed i x h) b).2 =
      G.coeff d i ((G.t i).symm (G.t i x)) b
    rw [(G.t i).left_inv hx]
    exact G.representative_coeff d i x hx h hh b
  · intro h i x hx b
    obtain ⟨g,hg,he⟩ := h i
    apply (hg x hx b).congr_of_eventuallyEq
    have ht : Tendsto (fun z : TVec n m × BVec n => z.1)
        (𝓝 (G.t i x,b)) (𝓝 (G.t i x)) := continuous_fst.continuousAt
    have hn : ∀ᶠ z : TVec n m × BVec n in 𝓝 (G.t i x,b),
        z.1 ∈ (G.t i).target :=
      ht.eventually ((G.t i).open_target.mem_nhds ((G.t i).map_source hx))
    filter_upwards [hn] with z hz
    have e := he ((G.t i).symm z.1) ((G.t i).map_target hz)
      (standardLift (d ((G.t i).symm z.1))) (standard_represents _) z.2
    rw [(G.t i).right_inv hz] at e
    exact e

def RightOn (d : X → QOp n m) (U : Set X) (H : X → Lift n m) : Prop :=
  G.SmoothOn U H ∧ ∀ x ∈ U, Right (d x) (H x)

def Inducing (d : X → QOp n m) (H : X → Lift n m) : Prop :=
  G.SmoothOn Set.univ H ∧ ∀ x b,
    H x b ∈ Ebar (d x) ∧ projection (pr n m) (H x b) = (0,b) ∧
      (Vbar n m).mkQ (H x b) = (d x).val b

/-- For a connection, inducing D is equivalent to equality of the
prescribed (1,0)-vertical coefficients in all adapted frames. -/
lemma inducing_iff (d : X → QOp n m) (H : X → Lift n m) :
    G.Inducing d H ↔ G.SmoothOn Set.univ H ∧ (∀ x, Projects (H x)) ∧
      ∀ i x, x ∈ (G.t i).source → ∀ b,
        (antiPart (G.framed i x (H x)) b).2 = G.coeff d i x b := by
  constructor
  · intro h
    refine ⟨h.1,fun x b => (h.2 x b).2.1,?_⟩
    intro i x hx b
    exact G.representative_coeff d i x hx (H x) (fun u => (h.2 x u).2.2) b
  · rintro ⟨hs,hp,hc⟩
    refine ⟨hs,?_⟩
    intro x b
    have hr : Represents (d x) (H x) := by
      apply (represents_iff_center (d x) (H x) (hp x)).mpr
      intro u
      have e := hc x x (G.center x) u
      unfold coeff at e
      simp only [G.framed_self] at e
      exact e
    exact ⟨(class_spec (d x) _ b (hr b)).1,hp x b,hr b⟩

/-- Invert the identity minor in chart i and transport the resulting
representative back into the coordinates centered at x. -/
def patch (d : X → QOp n m) (i : X) : X → Lift n m :=
  fun x => candidate (G.J x i x) (G.J i x x) (d x)

lemma patch_represents (d : X → QOp n m) (i x : X) (hx : x ∈ (G.t i).source) :
    Represents (d x) (G.patch d i x) :=
  candidate_represents (G.J x i x) (G.J i x x) (G.blocks i x x hx (G.center x)) (d x)

lemma patch_frame (d : X → QOp n m) (i x : X) (hx : x ∈ (G.t i).source)
    (b : BVec n) : G.framed i x (G.patch d i x) b = (b,G.coeff d i x b) := by
  apply candidate_frame (G.J x i x) (G.J i x x)
    (G.blocks x i x (G.center x) hx) (G.blocks i x x hx (G.center x))
  intro v
  exact (G.J_chain i x i x hx (G.center x) hx v).trans (G.J_self i x hx v)

/-- The local splitting has complexified blocks (0,Γ) and (b,0) in
the chosen chart. The free conjugate-vertical coefficient vanishes. -/
lemma patch_components (d : X → QOp n m) (i x : X) (hx : x ∈ (G.t i).source)
    (b : BVec n) :
    antiPart (G.framed i x (G.patch d i x)) b = (0,G.coeff d i x b) ∧
    holPart (G.framed i x (G.patch d i x)) b = (b,0) := by
  let R := G.framed i x (G.patch d i x)
  have hR (u : BVec n) : R u = (u,G.coeff d i x u) := G.patch_frame d i x hx u
  have hz : (antiPart R b).1 = 0 := by
    change (2 : ℝ)⁻¹ • ((R b).1 + Complex.I • (R (Complex.I • b)).1) = 0
    rw [hR b,hR (Complex.I • b)]
    change (2 : ℝ)⁻¹ • (b + Complex.I • Complex.I • b) = 0
    rw [i_twice,add_neg_cancel,smul_zero]
  have hp : antiPart R b = (0,G.coeff d i x b) :=
    Prod.ext hz (G.representative_coeff d i x hx _ (G.patch_represents d i x hx) b)
  have he := parts R b
  rw [hp,hR b] at he
  have hk : ((0 : BVec n),G.coeff d i x b) + holPart R b =
      ((0 : BVec n),G.coeff d i x b) + (b,(0 : BVec m)) := by
    rw [he]
    exact Prod.ext (zero_add b).symm (add_zero _).symm
  exact ⟨hp,add_left_cancel hk⟩

/-- Smoothness on all overlaps follows from the chain rule for the
coordinate changes and smoothness of their derivatives. -/
lemma patch_smooth (d : X → QOp n m) (hd : G.SmoothD d) (i : X) :
    G.SmoothOn (G.t i).source (G.patch d i) := by
  intro j x hj hi b
  let y := (G.t j x,b)
  let c : TVec n m × BVec n → X := fun z => (G.t j).symm z.1
  let a : TVec n m × BVec n → TVec n m := fun z => G.t i (c z)
  let u : TVec n m × BVec n → BVec n := fun z =>
    (fderiv ℝ (transition (G.t j) (G.t i)) z.1 (z.2,0)).1
  let g : TVec n m × BVec n → BVec m := fun z =>
    G.coeff d i ((G.t i).symm z.1) z.2
  let v : TVec n m × BVec n → TVec n m := fun z => (u z,g (a z,u z))
  have h₁ : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n => z.1) y :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n => z.2) y :=
    contDiff_snd.contDiffAt
  have h₀ : ContDiffAt ℝ ∞ (fun _ : TVec n m × BVec n => (0 : BVec m)) y :=
    contDiffAt_const
  have ha : ContDiffAt ℝ ∞ a y := by
    have hcomp := coord_comp (transition (G.t j) (G.t i))
      (fun z : TVec n m × BVec n => z.1) y (G.transition_smooth j i x hj hi) h₁
    exact hcomp
  have hay : a y = G.t i x := congrArg (fun p : X => G.t i p) ((G.t j).left_inv hj)
  have hu : ContDiffAt ℝ ∞ u y := by
    have h := ((G.transition_derivative_smooth j i x hj hi).comp y h₁).clm_apply
      (h₂.prodMk h₀)
    have hp : ContDiff ℝ ∞ (fun w : TVec n m => w.1) := contDiff_fst
    exact hp.contDiffAt.comp y h
  have hg : ContDiffAt ℝ ∞ g (a y,u y) := by
    rw [hay]
    exact hd i x hi (u y)
  have hgcomp := coord_comp g
    (fun z : TVec n m × BVec n => (a z,u z)) y hg (ha.prodMk hu)
  have hv : ContDiffAt ℝ ∞ v y := by
    have hpair := hu.prodMk hgcomp
    exact hpair
  have hk : ContDiffAt ℝ ∞ (fderiv ℝ (transition (G.t i) (G.t j))) (a y) := by
    rw [hay]
    exact G.transition_derivative_smooth i j x hi hj
  have hs : ContDiffAt ℝ ∞ (fun z =>
      fderiv ℝ (transition (G.t i) (G.t j)) (a z) (v z)) y :=
    (hk.comp y ha).clm_apply hv
  have ht : Tendsto (fun z : TVec n m × BVec n => z.1) (𝓝 y) (𝓝 (G.t j x)) :=
    h₁.continuousAt
  have hc : Tendsto c (𝓝 y) (𝓝 x) := (inverse_tendsto (G.t j) hj).comp ht
  have hn : ∀ᶠ z in 𝓝 y, c z ∈ (G.t i).source :=
    hc.eventually ((G.t i).open_source.mem_nhds hi)
  have htarget : ∀ᶠ z in 𝓝 y, z.1 ∈ (G.t j).target :=
    ht.eventually ((G.t j).open_target.mem_nhds ((G.t j).map_source hj))
  apply hs.congr_of_eventuallyEq
  filter_upwards [hn,htarget] with z hz hz'
  have hb : basePart (G.J j i (c z)) z.2 = u z := by
    change (fderiv ℝ (transition (G.t j) (G.t i))
      (G.t j ((G.t j).symm z.1)) (z.2,0)).1 = _
    rw [(G.t j).right_inv hz'] <;> rfl
  change G.framed j (c z) (G.patch d i (c z)) z.2 =
    G.J i j (c z) (u z,G.coeff d i ((G.t i).symm (G.t i (c z))) (u z))
  rw [G.framed_overlap i j (c z) hz ((G.t j).map_target hz'),hb,
    G.patch_frame d i (c z) hz,(G.t i).left_inv hz]

lemma patch_right (d : X → QOp n m) (hd : G.SmoothD d) (i : X) :
    G.RightOn d (G.t i).source (G.patch d i) := by
  refine ⟨G.patch_smooth d hd i,?_⟩
  intro x hx
  exact (right_iff _ _).mpr (G.patch_represents d i x hx)

end Atlas

end AdaptedLifts
end NzLean.ComplexGeometry
end
