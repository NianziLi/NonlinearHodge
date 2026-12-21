import NonlinearBKNMorphism.Geometry.Graphs.Descent
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity
import NonlinearBKNMorphism.Geometry.Products.RealAtlas
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import NonlinearBKNMorphism.Geometry.Graphs.InducedTransition

/-!
# The induced complex atlas of an immersed sub-fibration

Li–Sheng, Proposition 6.8(i). At a point, the tangent image in an ambient
complex chart is a complex subspace. Project onto it complex linearly and
apply the real inverse function theorem. These coordinates intertwine the
induced structure throughout a neighborhood, hence glue holomorphically.
This avoids an appeal to the general Newlander–Nirenberg theorem.
-/

open scoped Manifold ContDiff Topology
open Filter NonlinearHodge.PaperGeometry
noncomputable section

namespace NonlinearBKNMorphism.Graphs

namespace ComplexCoordinates

variable {D A E G X Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]

variable {J : X → D →ₗ[ℝ] D} {K : Z → A →ₗ[ℝ] A}

/-- A complex model chosen uniformly, even for an empty source. -/
abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  Fin (Module.finrank ℝ D / 2) → ℂ

/-- Project an injective real map with complex image onto a complex
model of the appropriate dimension. -/
theorem projection [FiniteDimensional ℂ G] (L : D →L[ℝ] G)
    (hi : Function.Injective L) (hI : ∀ v, Complex.I • L v ∈ LinearMap.range L.toLinearMap) :
    ∃ p : G →L[ℂ] Model D, Function.Bijective (fun v => p (L v)) := by
  let R : Submodule ℂ G :=
    { LinearMap.range L.toLinearMap with
      smul_mem' := by
        rintro z w ⟨v,rfl⟩
        change z • L v ∈ LinearMap.range L.toLinearMap
        rw [complex_smul_split]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨v,rfl⟩)
          (Submodule.smul_mem _ _ (hI v)) }
  let a : D ≃ₗ[ℝ] R := LinearEquiv.ofInjective L.toLinearMap hi
  have hdim : Module.finrank ℂ R = Module.finrank ℂ (Model D) := by
    have ht := Module.finrank_mul_finrank ℝ ℂ R
    rw [Complex.finrank_real_complex, ← a.finrank_eq] at ht
    simp [Model, ← ht]
  let b : R ≃ₗ[ℂ] Model D := LinearEquiv.ofFinrankEq R (Model D) hdim
  obtain ⟨p,hp⟩ := b.toLinearMap.exists_extend
  refine ⟨p.toContinuousLinearMap, ?_⟩
  have he : (fun v => p.toContinuousLinearMap (L v)) = b ∘ a := by
    funext v
    exact DFunLike.congr_fun hp (a v)
  rw [he]
  exact b.bijective.comp a.bijective

omit [IsScalarTower ℝ ℂ E] in
/-- The inverse function theorem in real coordinates. Restricting the chart
keeps the Cauchy–Riemann identity on the entire domain. -/
theorem local_chart [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) 1 X]
    {x : X} {g : X → E} {s : Set X} (hs : s ∈ 𝓝 x)
    (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) 1 g x)
    (hi : Function.Bijective (realD D E g x))
    (hJ : ∀ᶠ z in 𝓝 x, ∀ v, realD D E g z (J z v) = Complex.I • realD D E g z v) :
    ∃ c : Chart J E, x ∈ c.e.source ∧ ∀ z ∈ c.e.source, z ∈ s ∧ c.e z = g z := by
  let _ := FiniteDimensional.completeSpace ℝ D
  let a := chartAt D x
  let w := g ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source D x
  have hw : ContDiffWithinAt ℝ 1 w (Set.range (id : D → D)) (a x) :=
    (contMDiffAt_iff.mp hg).2
  rw [Set.range_id, contDiffWithinAt_univ] at hw
  let L := (LinearEquiv.ofBijective (realD D E g x).toLinearMap hi).toContinuousLinearEquiv
  have he : fderiv ℝ w (a x) = L.toContinuousLinearMap := by
    change _ = realD D E g x
    unfold realD mfderiv
    rw [ite_eq_left (hg.mdifferentiableAt one_ne_zero)]
    change _ = fderivWithin ℝ w (Set.range (id : D → D)) (a x)
    rw [Set.range_id, fderivWithin_univ]
  have hd : HasFDerivAt w L.toContinuousLinearMap (a x) :=
    he ▸ (hw.differentiableAt one_ne_zero).hasFDerivAt
  let b := hw.toOpenPartialHomeomorph w hd one_ne_zero
  let e := a.trans b
  have hx : x ∈ e.source := ⟨ha, hw.mem_toOpenPartialHomeomorph_source hd one_ne_zero⟩
  have eq (y : X) (hy : y ∈ a.source) : e y = g y := congrArg g (a.left_inv hy)
  have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) 1 b.symm (e x) :=
    contMDiffAt_iff_contDiffAt.mpr (hw.to_localInverse hd one_ne_zero)
  have ha' : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) 1 a.symm (b.symm (e x)) :=
    (contMDiffOn_chart_symm (x := x)).contMDiffAt
      (a.open_target.mem_nhds (e.map_source hx).2)
  have hi' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) 1 e.symm (e x) := ha'.comp (e x) hb
  let U := {z | z ∈ s ∧ ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) 1 g z ∧
    (∀ v, realD D E g z (J z v) = Complex.I • realD D E g z v) ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) 1 e.symm (e z)}
  have hU : U ∈ 𝓝 x :=
    (show ∀ᶠ z in 𝓝 x, z ∈ s from hs).and (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hg).and
      (hJ.and ((e.continuousAt hx).eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hi'))))
  have hag (z : X) (hz : z ∈ (e.restr U).source) : e.restr U =ᶠ[𝓝 z] g := by
    filter_upwards [a.open_source.eventually_mem hz.1.1] with t ht using eq t ht
  refine ⟨⟨e.restr U, ?_, ?_, ?_⟩, ⟨hx, mem_interior_iff_mem_nhds.mpr hU⟩,
    fun z hz => ⟨(interior_subset hz.2).1, eq z hz.1.1⟩⟩
  · exact fun z hz => (interior_subset hz.2).2.1.congr_of_eventuallyEq (hag z hz)
  · intro y hy
    have hy' : e.symm y ∈ U := interior_subset hy.2
    have h := hy'.2.2.2
    rw [e.right_inv hy.1] at h
    exact h
  · intro z hz v
    rw [realD_congr (hag z hz)]
    exact (interior_subset hz.2).2.2.1 v

/-- Each coordinate system comes from a fixed complex-linear projection of
one ambient chart, even away from the center. -/
structure Projected (J : X → D →ₗ[ℝ] D) (T : Cover K G) (f : X → Z)
    extends Cover J (Model D) where
  p : X → G →L[ℂ] Model D
  into : ∀ x z, z ∈ (atPoint x).e.source → f z ∈ (T.atPoint (f x)).e.source
  coord : ∀ x z, z ∈ (atPoint x).e.source → (atPoint x).e z = p x ((T.atPoint (f x)).e (f z))

theorem realD_proj (p : G →L[ℂ] E) {f : X → G} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,G) f x) (v : D) :
    realD D E (p ∘ f) x v = p (realD D G f x v) := by
  let r := p.restrictScalars ℝ
  have hr : MDifferentiableAt 𝓘(ℝ,G) 𝓘(ℝ,E) p (f x) :=
    mdifferentiableAt_iff_differentiableAt.mpr (r.differentiableAt)
  rw [realD_comp x hr hf, realD_model, show fderiv ℝ p (f x) = r from r.hasFDerivAt.fderiv]
  rfl

/-- The cover is constructed from the immersion and an ambient realization
of the complex structure. Neither a source atlas nor local inverses are inputs. -/
theorem projected_exists [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) 1 X]
    [FiniteDimensional ℂ G] (T : Cover K G) {f : X → Z}
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) 1 f) (hi : ∀ x, Function.Injective (realD D A f x))
    (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v)) :
    Nonempty (Projected J T f) := by
  have loc (x : X) : ∃ (p : G →L[ℂ] Model D) (c : Chart J (Model D)),
      x ∈ c.e.source ∧ ∀ z ∈ c.e.source,
        f z ∈ (T.atPoint (f x)).e.source ∧ c.e z = p ((T.atPoint (f x)).e (f z)) := by
    let d := T.atPoint (f x)
    have hx : f x ∈ d.e.source := T.mem _
    let w := d.e ∘ f
    have hw (z : X) (hz : f z ∈ d.e.source) :
        ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,G) 1 w z := (d.forward _ hz).comp z (hf z)
    have he (z : X) (hz : f z ∈ d.e.source) :
        realD D G w z = (realD A G d.e (f z)).comp (realD D A f z) :=
      realD_comp z ((d.forward _ hz).mdifferentiableAt one_ne_zero)
        ((hf z).mdifferentiableAt one_ne_zero)
    have hc (z : X) (hz : f z ∈ d.e.source) (v : D) :
        realD D G w z (J z v) = Complex.I • realD D G w z v := by
      rw [he z hz, ContinuousLinearMap.comp_apply, h, d.cr _ hz, ContinuousLinearMap.comp_apply]
    have hinj : Function.Injective (realD D G w x) := by
      rw [he x hx]
      exact (d.left hx).injective.comp (hi x)
    obtain ⟨p,hp⟩ := projection (realD D G w x) hinj (fun v => ⟨J x v, hc x hx v⟩)
    have hw' := (hw x hx).mdifferentiableAt one_ne_zero
    have hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Model D) 1 (p ∘ w) x :=
      (contMDiffAt_iff_contDiffAt.mpr (p.restrictScalars ℝ).contDiff.contDiffAt).comp x (hw x hx)
    have hb : Function.Bijective (realD D (Model D) (p ∘ w) x) := by
      rw [show (realD D (Model D) (p ∘ w) x : D → Model D) = _ from funext (realD_proj p hw')]
      exact hp
    have hs : f ⁻¹' d.e.source ∈ 𝓝 x := (hf x).continuousAt.preimage_mem_nhds
      (d.e.open_source.mem_nhds hx)
    have hcr : ∀ᶠ z in 𝓝 x, ∀ v, realD D (Model D) (p ∘ w) z (J z v) =
        Complex.I • realD D (Model D) (p ∘ w) z v := by
      filter_upwards [hs] with z hz v
      have hz' := (hw z hz).mdifferentiableAt one_ne_zero
      rw [realD_proj p hz', realD_proj p hz', hc z hz, map_smul]
    obtain ⟨c,hx',ht⟩ := local_chart hs hg hb hcr
    exact ⟨p,c,hx',ht⟩
  choose p c hx hc using loc
  exact ⟨⟨⟨c,hx⟩,p,fun x z hz => (hc x z hz).1,fun x z hz => (hc x z hz).2⟩⟩

/-- Coordinate components of a field, in the real tangent identification
used by the original bundle. -/
def Chart.field (c : Chart J E) (a : X → D) (y : E) : E :=
  realD D E c.e (c.e.symm y) (a (c.e.symm y))

/-- The actual complex differential identifies the two coordinate expressions
of related fields. -/
theorem Chart.related (c : Chart J E) (d : Chart K G) {f : X → Z}
    (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
    (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v))
    {a : X → D} {b : Z → A} (ha : ∀ x, realD D A f x (a x) = b (f x))
    {y : E} (hy : y ∈ c.e.target) (hz : f (c.e.symm y) ∈ d.e.source) :
    fderiv ℂ (d.e ∘ f ∘ c.e.symm) y (c.field a y) =
      d.field b ((d.e ∘ f ∘ c.e.symm) y) := by
  have hd := c.holomorphic d hy hz (hf _) (h _)
  have hr := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  have hu := (c.inverse y hy).mdifferentiableAt one_ne_zero
  have hv := (d.forward _ hz).mdifferentiableAt one_ne_zero
  refine (DFunLike.congr_fun hr.symm (c.field a y)).trans ?_
  rw [← realD_model, realD_comp y hv ((hf _).comp y hu), realD_comp y (hf _) hu]
  have he := c.left (c.e.map_target hy) (a (c.e.symm y))
  rw [c.e.right_inv hy] at he
  simp only [ContinuousLinearMap.comp_apply, field, Function.comp_apply, d.e.left_inv hz, he, ha]

namespace Projected

variable {T : Cover K G} {f : X → Z} (C : Projected J T f)
  (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
  (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v))
  {a b : X → D} {g k : Z → A}

def rep (x : X) : Model D → G := (T.atPoint (f x)).e ∘ f ∘ (C.atPoint x).e.symm

omit [IsScalarTower ℝ ℂ G] in
theorem maps (x : X) {y : Model D} (hy : y ∈ (C.atPoint x).e.target) :
    C.rep x y ∈ (T.atPoint (f x)).e.target :=
  (T.atPoint _).e.map_source (C.into _ _ ((C.atPoint x).e.map_target hy))

include hf h in
theorem diff (x : X) {y : Model D} (hy : y ∈ (C.atPoint x).e.target) :
    DifferentiableAt ℂ (C.rep x) y :=
  (C.atPoint x).holomorphic (T.atPoint _) hy (C.into _ _ ((C.atPoint x).e.map_target hy))
    (hf _) (h _)

include hf h in
theorem field_eq (ha : ∀ z, realD D A f z (a z) = g (f z))
    (x : X) {y : Model D} (hy : y ∈ (C.atPoint x).e.target) :
    (C.atPoint x).field a y = C.p x ((T.atPoint (f x)).field g (C.rep x y)) := by
  let c := C.atPoint x
  have he : C.p x ∘ C.rep x =ᶠ[𝓝 y] id := by
    filter_upwards [c.e.open_target.eventually_mem hy] with t ht
    exact (C.coord x _ (c.e.map_target ht)).symm.trans (c.e.right_inv ht)
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp y (C.p x).differentiableAt (C.diff hf h x hy),
    ContinuousLinearMap.fderiv, fderiv_id] at hd
  have hu : fderiv ℂ (C.rep x) y (c.field a y) = (T.atPoint (f x)).field g (C.rep x y) :=
    c.related (T.atPoint _) hf h ha hy (C.into _ _ (c.e.map_target hy))
  rw [← hu]
  exact DFunLike.congr_fun hd.symm (c.field a y)

include hf h in
theorem field_deriv (ha : ∀ z, realD D A f z (a z) = g (f z))
    (x : X) {y : Model D} (hy : y ∈ (C.atPoint x).e.target)
    (hg : DifferentiableAt ℂ ((T.atPoint (f x)).field g) (C.rep x y)) :
    HasFDerivAt ((C.atPoint x).field a)
      ((C.p x).comp ((fderiv ℂ ((T.atPoint (f x)).field g) (C.rep x y)).comp
        (fderiv ℂ (C.rep x) y))) y := by
  refine ((C.p x).hasFDerivAt.comp y
    (hg.hasFDerivAt.comp y (C.diff hf h x hy).hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [(C.atPoint x).e.open_target.eventually_mem hy] with t ht
  exact C.field_eq hf h ha x ht

include hf h in
theorem commuting (ha : ∀ z, realD D A f z (a z) = g (f z))
    (hb : ∀ z, realD D A f z (b z) = k (f z))
    (x : X) {y : Model D} (hy : y ∈ (C.atPoint x).e.target)
    (hg : DifferentiableAt ℂ ((T.atPoint (f x)).field g) (C.rep x y))
    (hk : DifferentiableAt ℂ ((T.atPoint (f x)).field k) (C.rep x y))
    (hzero : VectorField.lieBracket ℂ ((T.atPoint (f x)).field g)
      ((T.atPoint (f x)).field k) (C.rep x y) = 0) :
    VectorField.lieBracket ℂ ((C.atPoint x).field a) ((C.atPoint x).field b) y = 0 := by
  have hu (a : X → D) (g : Z → A) (he : ∀ z, realD D A f z (a z) = g (f z)) :
      fderiv ℂ (C.rep x) y ((C.atPoint x).field a y) =
        (T.atPoint (f x)).field g (C.rep x y) :=
    (C.atPoint x).related (T.atPoint _) hf h he hy
      (C.into _ _ ((C.atPoint x).e.map_target hy))
  rw [VectorField.lieBracket, (C.field_deriv hf h ha x hy hg).fderiv,
    (C.field_deriv hf h hb x hy hk).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hu _ _ ha, hu _ _ hb]
  rw [← map_sub]
  exact (congrArg (C.p x) hzero).trans (map_zero _)

end Projected
end ComplexCoordinates

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexCoordinates

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}



/-- A pointwise splitting follows from the bundle trivializations. -/
theorem horizontal_nonempty (P : ComplexFiberBundleOver B V X S Y) :
    Nonempty (Horizontal P) := by
  have hloc (x : X) : ∃ L : B →ₗ[ℝ] RealT B V x,
      ∀ b, bundleD (B := B) (V := V) P.f x (L b) = b := by
    obtain ⟨c⟩ := Products.adaptedSmooth_exists P x _ rfl
    have hc := (c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)).mdifferentiableAt
      (by decide)
    have hc' := (c.backward.contMDiffAt
      (c.a.open_target.mem_nhds (c.a.map_source c.mem))).mdifferentiableAt (by decide)
    let L := realD (B × V) (B × V) c.a.symm (c.a x)
    let p := ContinuousLinearMap.fst ℝ B V
    have he : chartAt B (P.f x) ∘ P.f =ᶠ[𝓝 x] p ∘ c.a := by
      filter_upwards [c.a.open_source.eventually_mem c.mem] with y hy
      exact (c.over y hy).2.symm
    have hp : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) p (c.a x) :=
      mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
    have hr := realD_congr (D := B × V) (A := B) he
    rw [realD_comp x hp hc, realD_model, p.hasFDerivAt.fderiv] at hr
    have heq : realD (B × V) B P.f x = realD (B × V) B (chartAt B (P.f x) ∘ P.f) x := by
      unfold realD mfderiv
      rw [ite_eq_left (P.smooth.mdifferentiable (by decide) x),
        ite_eq_left ((hp.comp x hc).congr_of_eventuallyEq he)]
      rfl
    have hg := realD_left_inv c.a.symm (c.a.map_source c.mem) hc'
      (by rw [c.a.left_inv c.mem]; exact hc)
    rw [c.a.left_inv c.mem] at hg
    refine ⟨L.toLinearMap.comp (LinearMap.inl ℝ B V), fun b => ?_⟩
    change realD (B × V) B P.f x (L (b,0)) = b
    rw [heq, hr]
    exact congrArg Prod.fst (hg (b,0))
  choose L hL using hloc
  exact ⟨⟨L,hL⟩⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

/-- The total real tangent identification attached to the preferred chart. -/
def TotalJ.endomorphism (I : TotalJ P) (x : X) : B × V →ₗ[ℝ] B × V := I.J x

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (I : TotalJ P) (K : TotalJ Q)

/-- The tensor statement does not require any prescribed source splitting. -/
theorem higgsTangent_iff_induced (η : HiggsTensor Q)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I K η ↔ ∃! data : TotalJ P × HiggsTensor P,
      F.IsHiggs data.1 K data.2 η :=
  F.higgsTangent_iff_existsUnique I K η (Classical.choice (horizontal_nonempty P)) hi hf

/-- Pointwise horizontal lifts in part (ii), using only local triviality
and the immersion. Smoothness and curvature are separate properties. -/
theorem flatTangent_iff_induced (L : Horizontal Q) (hi : F.FiberImmersion) :
    F.FlatTangent L ↔ ∃! H : Horizontal P, F.IsFlat H L :=
  F.flatTangent_iff_existsUnique L (Classical.choice (horizontal_nonempty P)) hi

theorem induced_atlas (T : Cover K.endomorphism G)
    (hi : F.FiberImmersion) (h : F.Pseudoholomorphic I K) :
    Nonempty (Projected I.endomorphism T F.map) := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  exact projected_exists T (F.smooth.of_le (by simp)) (F.immersion hi) h

omit [FiniteDimensional ℂ G] in
theorem induced_holomorphic (T : Cover K.endomorphism G)
    (C : Cover I.endomorphism (Model (B × V))) (h : F.Pseudoholomorphic I K) :
    letI := C.charts
    letI := T.charts
    IsManifold 𝓘(ℂ,Model (B × V)) 1 X ∧ MDifferentiable 𝓘(ℂ,Model (B × V)) 𝓘(ℂ,G) F.map ∧
      MDifferentiable 𝓘(ℂ,Model (B × V)) 𝓘(ℂ,B) P.f :=
  ⟨C.manifold, C.holomorphic T (F.smooth.mdifferentiable (by decide)) h,
    C.holomorphic_base (P.smooth.mdifferentiable (by decide)) I.base⟩

end SmoothMorphism

namespace HiggsTensor

/-- Contract with the base vector of constant coordinates `b` in the chart
at `s`. Components at each point are read in its preferred real chart. -/
def contraction (θ : HiggsTensor P) (s : S) (b : B) (x : X) : B × V :=
  (θ.theta x (realD B B (chartAt B s).symm (chartAt B s (P.f x)) b)).val

/-- The two Higgs equations in a covering by complex charts. We test every
base chart on the full overlap with it, and all constant base directions.
Both conditions use components of the given tensor in the actual charts. -/
structure Integrable (θ : HiggsTensor P) {I : TotalJ P}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (C : Cover I.endomorphism E) : Prop where
  hol : ∀ (x : X) (s : S) (y : E), y ∈ (C.atPoint x).e.target →
    P.f ((C.atPoint x).e.symm y) ∈ (chartAt B s).source → ∀ b,
    DifferentiableAt ℂ ((C.atPoint x).field (θ.contraction s b)) y
  commute : ∀ (x : X) (s : S) (y : E), y ∈ (C.atPoint x).e.target →
    P.f ((C.atPoint x).e.symm y) ∈ (chartAt B s).source → ∀ b b',
    VectorField.lieBracket ℂ ((C.atPoint x).field (θ.contraction s b))
      ((C.atPoint x).field (θ.contraction s b')) y = 0

end HiggsTensor

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (I : TotalJ P) (K : TotalJ Q)
  (θ : HiggsTensor P) (η : HiggsTensor Q)

theorem contraction_related (h : F.IsHiggs I K θ η) (s : S) (b : B) (x : X) :
    realD (B × V) (B × W) F.map x (θ.contraction s b x) =
      η.contraction s b (F.map x) := by
  unfold HiggsTensor.contraction
  rw [F.over_apply]
  exact congrArg Subtype.val (h.2 x _)

omit [FiniteDimensional ℂ G] in
/-- Holomorphicity and commutativity descend in the constructed atlas
using its fixed linear projections. -/
theorem induced_integrable {T : Cover K.endomorphism G}
    (C : Projected I.endomorphism T F.map) (h : F.IsHiggs I K θ η) (hη : η.Integrable T) :
    θ.Integrable C.toCover := by
  have hf := F.smooth.mdifferentiable (by decide)
  have hp : ∀ x v, realD (B × V) (B × W) F.map x (I.endomorphism x v) =
      K.endomorphism (F.map x) (realD (B × V) (B × W) F.map x v) := h.1
  have he (x : X) (s : S) (y : Model (B × V)) (hy : y ∈ (C.atPoint x).e.target)
      (hs : P.f ((C.atPoint x).e.symm y) ∈ (chartAt B s).source) :
      Q.f ((T.atPoint (F.map x)).e.symm (C.rep x y)) ∈ (chartAt B s).source := by
    simp only [Projected.rep, Function.comp_apply,
      (T.atPoint _).e.left_inv (C.into _ _ ((C.atPoint x).e.map_target hy)), F.over_apply]
    exact hs
  constructor
  · intro x s y hy hs b
    exact (C.field_deriv hf hp (F.contraction_related I K θ η h s b) x hy
      (hη.hol _ s _ (C.maps x hy) (he _ _ _ hy hs) b)).differentiableAt
  · intro x s y hy hs b b'
    have h' := hη.hol _ s _ (C.maps x hy) (he x s y hy hs)
    exact C.commuting hf hp (F.contraction_related I K θ η h s b)
      (F.contraction_related I K θ η h s b') x hy (h' b) (h' b')
      (hη.commute _ s _ (C.maps x hy) (he x s y hy hs) b b')

/-- Proposition 6.8(i) with an integrable ambient Higgs bundle. The source
tensors are unique. The atlas is constructed, with no uniqueness requirement
on the particular charts. -/
theorem higgsTangent_iff_induced_bundle (T : Cover K.endomorphism G) (hη : η.Integrable T)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I K η ↔ ∃! data : TotalJ P × HiggsTensor P,
      F.IsHiggs data.1 K data.2 η ∧
      ∃ C : Projected data.1.endomorphism T F.map, data.2.Integrable C.toCover ∧
        (letI := C.toCover.charts
         letI := T.charts
         IsManifold 𝓘(ℂ,Model (B × V)) 1 X ∧
           MDifferentiable 𝓘(ℂ,Model (B × V)) 𝓘(ℂ,G) F.map ∧
           MDifferentiable 𝓘(ℂ,Model (B × V)) 𝓘(ℂ,B) P.f) := by
  constructor
  · intro ht
    obtain ⟨d,hd,hu⟩ := (F.higgsTangent_iff_induced I K η hi hf).mp ht
    obtain ⟨C⟩ := F.induced_atlas d.1 K T hi hd.1
    exact ⟨d, ⟨hd,C,F.induced_integrable d.1 K d.2 η C hd hη,
      F.induced_holomorphic d.1 K T C.toCover hd.1⟩, fun a ha => hu a ha.1⟩
  · rintro ⟨⟨I',θ'⟩, ⟨⟨hj,hθ⟩,_⟩,_⟩
    rw [F.higgsTangent_split I K η hf, F.dbarTangent_iff]
    exact ⟨fun x a => ⟨I'.J x a, hj x a⟩, fun x a => ⟨θ'.theta x _, hθ x _⟩⟩

end SmoothMorphism
end NonlinearBKNMorphism.Graphs

/-!
# Ehresmann connections induced by a sub-fibration

Li–Sheng, Proposition 6.8(ii). The tangent map intertwines vertical
projectors. A smooth local left inverse of the immersion therefore gives
smoothness of the source projector on the entire tangent bundle. In product
charts the Lie brackets of the horizontal lifts agree by naturality.
-/

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

open ComplexCoordinates Sections Coupling.Global

namespace Immersed

variable {D A X Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ D] [FiniteDimensional ℝ A]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]

/-- Split the derivative at the center, then invert the square coordinate map.
The resulting local retraction is smooth at the center. -/
theorem leftInverse {f : X → Z} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f x) (hi : Function.Injective (realD D A f x)) :
    ∃ g : Z → X, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,D) ∞ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  let _ := FiniteDimensional.completeSpace ℝ D
  let c := chartAt D x
  let d := chartAt A (f x)
  let w := d ∘ f ∘ c.symm
  have hc : x ∈ c.source := mem_chart_source _ _
  have hd : f x ∈ d.source := mem_chart_source _ _
  have hw : ContDiffWithinAt ℝ ∞ w (Set.range (id : D → D)) (c x) :=
    (contMDiffAt_iff.mp hf).2
  rw [Set.range_id, contDiffWithinAt_univ] at hw
  have he : fderiv ℝ w (c x) = realD D A f x := by
    unfold realD mfderiv
    rw [ite_eq_left (hf.mdifferentiableAt (by simp))]
    change _ = fderivWithin ℝ w (Set.range (id : D → D)) (c x)
    rw [Set.range_id, fderivWithin_univ]
  obtain ⟨L,hL⟩ := (realD D A f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let p := L.toContinuousLinearMap
  let e := ContinuousLinearEquiv.refl ℝ D
  have hv : ContDiffAt ℝ ∞ (p ∘ w) (c x) := p.contDiff.contDiffAt.comp _ hw
  have hs : HasFDerivAt (p ∘ w) e.toContinuousLinearMap (c x) := by
    have he' : p.comp (fderiv ℝ w (c x)) = e.toContinuousLinearMap := by
      rw [he]
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
    rw [← he']
    exact p.hasFDerivAt.comp _ (hw.differentiableAt (by simp)).hasFDerivAt
  let r := hv.toOpenPartialHomeomorph (p ∘ w) hs (by simp)
  have hr : c x ∈ r.source := hv.mem_toOpenPartialHomeomorph_source hs (by simp)
  have eq (z : X) (hz : z ∈ c.source) : p (d (f z)) = r (c z) := by
    change p (d (f z)) = p (d (f (c.symm (c z))))
    rw [c.left_inv hz]
  refine ⟨c.symm ∘ r.symm ∘ p ∘ d, ?_, ?_⟩
  · have h₁ : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ d (f x) :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
    have h₂ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ r.symm (p (d (f x))) := by
      rw [eq _ hc]
      exact contMDiffAt_iff_contDiffAt.mpr (hv.to_localInverse hs (by simp))
    have h₃ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (r.symm (p (d (f x)))) := by
      rw [eq _ hc, r.left_inv hr]
      exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
    have h₄ : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,D) ∞ (p ∘ d) (f x) :=
      (contMDiffAt_iff_contDiffAt.mpr p.contDiff.contDiffAt).comp (f x) h₁
    exact h₃.comp (f x) (h₂.comp (f x) h₄)
  · filter_upwards [c.open_source.eventually_mem hc,
      (c.continuousAt hc).eventually (r.open_source.eventually_mem hr)] with z hz hz'
    simp only [Function.comp_apply, eq z hz, r.left_inv hz', c.left_inv hz, id_eq]

/-- Smoothness of an endomorphism of the tangent bundle over the identity
can be tested after applying the tangent map of the immersion. -/
theorem smooth_of_related {f : X → Z}
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f) (hi : ∀ x, Function.Injective (realD D A f x))
    {a : X → D → D} {b : Z → A → A}
    (hb : ContMDiff (𝓘(ℝ,A).prod 𝓘(ℝ,A)) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun t : TangentBundle 𝓘(ℝ,A) Z => (⟨t.1,b t.1 t.2⟩ : TangentBundle 𝓘(ℝ,A) Z)))
    (h : ∀ x v, realD D A f x (a x v) = b (f x) (realD D A f x v)) :
    ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) ∞
      (fun t : TangentBundle 𝓘(ℝ,D) X => (⟨t.1,a t.1 t.2⟩ : TangentBundle 𝓘(ℝ,D) X)) := by
  intro t
  obtain ⟨g,hg,he⟩ := leftInverse (hf t.1) (hi t.1)
  have hg' : ∀ᶠ z in 𝓝 (f t.1), MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,D) g z := by
    have h₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hg.of_le (by simp))
    exact h₁.mono fun _ hz => hz.mdifferentiableAt one_ne_zero
  have hπ : ContinuousAt (fun u : TangentBundle 𝓘(ℝ,D) X => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  have h₁ := (hb.comp (hf.contMDiff_tangentMap (m := ∞) (by simp))) t
  apply ((hg.contMDiffAt_tangentMap (X := ⟨f t.1,b (f t.1) (realD D A f t.1 t.2)⟩)
    (m := ∞) (by simp)).comp t h₁).congr_of_eventuallyEq
  filter_upwards [hπ.eventually he.eventuallyEq_nhds, hπ.eventually
    ((hf t.1).continuousAt.eventually hg')] with u hu hu'
  have hl := realD_congr (D := D) (A := D) hu
  rw [realD_comp u.1 hu' ((hf _).mdifferentiableAt (by simp)), realD_id] at hl
  change (⟨u.1,a u.1 u.2⟩ : TangentBundle 𝓘(ℝ,D) X) =
    ⟨g (f u.1),realD A D g (f u.1) (b (f u.1) (realD D A f u.1 u.2))⟩
  have h₀ : g (f u.1) = u.1 := hu.eq_of_nhds
  have hl' : realD A D g (f u.1) (realD D A f u.1 (a u.1 u.2)) = a u.1 u.2 :=
    DFunLike.congr_fun hl _
  exact congrArg₂ (fun (x : X) (v : D) => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,D) X)) h₀.symm
    (hl'.symm.trans (congrArg (realD A D g (f u.1)) (h u.1 u.2)))

end Immersed
universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}



/-- Flatness on the coordinate axes of every preferred base chart,
using the manifold Lie bracket on the original bundle. -/
def FlatConnection (H : RealConnection B V P.f) : Prop :=
  ∀ r x, P.f x ∈ (chartAt B r).source → ∀ a b : B, curvatureAxis H r a b x = 0

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (G : RealConnection B W Q.f)

/-- Upgrade the unique pointwise splitting to a smooth Ehresmann connection
by descending the actual vertical projector on the tangent bundle. -/
def pullConnection (H : Horizontal P) (hi : F.FiberImmersion)
    (h : F.IsFlat H (realHorizontal Q G)) : RealConnection B V P.f where
  smoothProjection := P.smooth
  lift := H.lift
  right := H.base
  smooth := by
    let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
    apply Immersed.smooth_of_related F.smooth (F.immersion hi)
      (a := fun x v => v - (show B × V from H.lift x (bundleD (B := B) (V := V) P.f x v)))
      (b := fun z v => v - (show B × W from G.lift z (bundleD (B := B) (V := W) Q.f z v))) G.smooth
    intro x v
    change F.d x ((show RealT B V x from v) - H.lift x (bundleD (B := B) (V := V) P.f x v)) =
      F.d x v - G.lift (F.map x) (bundleD (B := B) (V := W) Q.f (F.map x) (F.d x v))
    rw [map_sub, h]
    exact congrArg (fun b => F.d x v - G.lift (F.map x) b) (F.d_over x v).symm

/-- Existence and uniqueness as smooth connections, without flatness
of the ambient connection. -/
theorem flatTangent_iff_connection (hi : F.FiberImmersion) :
    F.FlatTangent (realHorizontal Q G) ↔
      ∃! H : RealConnection B V P.f, F.IsFlat (realHorizontal P H) (realHorizontal Q G) := by
  constructor
  · intro ht
    obtain ⟨H,h,hu⟩ := (F.flatTangent_iff_induced _ hi).mp ht
    refine ⟨F.pullConnection G H hi h, h, ?_⟩
    intro H' h'
    have he : H'.lift = H.lift := congrArg Horizontal.lift (hu (realHorizontal P H') h')
    exact RealConnection.mk.injEq _ _ _ _ _ _ _ _ |>.mpr he
  · rintro ⟨H,h,_⟩ x a
    let b := bundleD (B := B) (V := V) P.f x a
    have hv : a - H.lift x b ∈ verticalSpace B V P.f x := by
      rw [LinearMap.mem_ker, map_sub, H.right, sub_self]
    exact ⟨⟨_,hv⟩, by change _ = F.d x (a - H.lift x b); rw [map_sub, ← h x]; rfl⟩

end SmoothMorphism

namespace FlatCoordinates

open Products

variable {x : X} {r : S}

/-- The product chart can be chosen over any preferred base chart meeting
the projection of the point. -/
theorem adapted (hx : P.f x ∈ (chartAt B r).source) :
    Nonempty (AdaptedSmooth P x r) := by
  obtain ⟨U,e,hxU,h⟩ := P.locallyTrivial (P.f x)
  have he : x ∈ e.source := by rw [h.source_eq]; exact hxU
  let y := (e x).2
  let c := e.trans ((chartAt B r).prod (chartAt V y))
  refine ⟨⟨c, ?_, ?_, h.forward_smooth r y, ?_⟩⟩
  · refine ⟨he, ?_, mem_chart_source V y⟩
    change (e x).1 ∈ (chartAt B r).source
    rw [h.over_base _ he]
    exact hx
  · intro z hz
    have hp := h.over_base z hz.1
    exact ⟨hp ▸ (show (e z).1 ∈ (chartAt B r).source from hz.2.1), congrArg _ hp⟩
  · exact (h.inverse_smooth r y).mono fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩

variable (c : AdaptedSmooth P x r) (H : RealConnection B V P.f)

/-- Horizontal fields in this chart. -/
def axis (b : B) (t : B × V) : B × V :=
  realD (B × V) (B × V) c.a (c.a.symm t) (horizontalAxis H r b (c.a.symm t))

theorem inverse {z : X} (hz : z ∈ c.a.source) :
    (realD (B × V) (B × V) c.a z).inverse =
      realD (B × V) (B × V) c.a.symm (c.a z) := by
  have hf := (c.forward.contMDiffAt (c.a.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hg := (c.backward.contMDiffAt
    (c.a.open_target.mem_nhds (c.a.map_source hz))).mdifferentiableAt (by simp)
  have he := realD_left_inv c.a.symm (c.a.map_source hz) hg (by rw [c.a.left_inv hz]; exact hf)
  rw [c.a.left_inv hz] at he
  exact ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext he)
    (ContinuousLinearMap.ext (realD_left_inv c.a hz hf hg))

theorem push_axis {z : X} (hz : z ∈ c.a.source) (b : B) :
    realD (B × V) (B × V) c.a.symm (c.a z) (axis c H b (c.a z)) =
      horizontalAxis H r b z := by
  have hf := (c.forward.contMDiffAt (c.a.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hg := (c.backward.contMDiffAt
    (c.a.open_target.mem_nhds (c.a.map_source hz))).mdifferentiableAt (by simp)
  rw [axis, c.a.left_inv hz]
  exact realD_left_inv c.a hz hf hg _

theorem base {t : B × V} (ht : t ∈ c.a.target) (b : B) :
    realD (B × V) B P.f (c.a.symm t) (realD (B × V) (B × V) c.a.symm t (b,0)) =
      baseAxis r b (P.f (c.a.symm t)) := by
  let _ := realBaseManifold B S
  let k := chartAt B r
  have he : P.f ∘ c.a.symm =ᶠ[𝓝 t] k.symm ∘ Prod.fst := by
    filter_upwards [c.a.open_target.eventually_mem ht] with z hz
    have h : z.1 = k (P.f (c.a.symm z)) := by
      have h := (c.over _ (c.a.map_target hz)).2
      rw [c.a.right_inv hz] at h
      exact h
    exact (k.left_inv (c.over _ (c.a.map_target hz)).1).symm.trans (congrArg k.symm h.symm)
  have ht' : t.1 = k (P.f (c.a.symm t)) := by
    have h := (c.over _ (c.a.map_target ht)).2
    rw [c.a.right_inv ht] at h
    exact h
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k.symm t.1 := by
    rw [ht']
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (n := 1) (x := r)).contMDiffAt
      (k.open_target.mem_nhds (k.map_source (c.over _ (c.a.map_target ht)).1))).mdifferentiableAt
      one_ne_zero
  let p := ContinuousLinearMap.fst ℝ B V
  have hp : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) p t :=
    mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
  have hd := realD_congr (D := B × V) (A := B) he
  have hc := (c.backward.contMDiffAt (c.a.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  change _ = realD (B × V) B (k.symm ∘ p) t at hd
  rw [realD_comp t (P.smooth.mdifferentiable (by simp) _) hc, realD_comp (f := ⇑p) t hk hp,
    realD_model, p.hasFDerivAt.fderiv] at hd
  change _ = realD B B k.symm (k (P.f (c.a.symm t))) b
  rw [← ht']
  exact DFunLike.congr_fun hd (b,0)

theorem smooth {t : B × V} (ht : t ∈ c.a.target) (b : B) :
    ContDiffAt ℝ ∞ (axis c H b) t := by
  have hp := c.backward.contMDiffAt (c.a.open_target.mem_nhds ht)
  have hq := c.forward.contMDiffAt (c.a.open_source.mem_nhds (c.a.map_target ht))
  apply (chart_horizontal H hp hq (b,0)).congr_of_eventuallyEq
  filter_upwards [c.a.open_target.eventually_mem ht] with z hz
  exact congrArg (fun v => realD (B × V) (B × V) c.a (c.a.symm z) (H.lift (c.a.symm z) v))
    (base c hz b).symm

private theorem axis_diff (a : B) :
    MDifferentiableAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V))
      (fun z => (⟨z,axis c H a z⟩ : TangentBundle 𝓘(ℝ,B × V) (B × V))) (c.a x) := by
  apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  simpa only [trivializationAt_model_space_apply] using!
    (contMDiffAt_iff_contDiffAt.mpr (smooth c H (c.a.map_source c.mem) a))

private theorem pull_axis (a : B) :
    mpullback 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) c.a (axis c H a) =ᶠ[𝓝 x] horizontalAxis H r a := by
  filter_upwards [c.a.open_source.eventually_mem c.mem] with z hz
  change (realD (B × V) (B × V) c.a z).inverse (axis c H a (c.a z)) = _
  rw [inverse c hz]
  exact push_axis c H hz a

/-- The chart derivative transports the manifold curvature to the Lie
bracket of the coordinate fields. -/
theorem curvature (a b : B) :
    realD (B × V) (B × V) c.a x (curvatureAxis H r a b x) =
      lieBracket ℝ (axis c H a) (axis c H b) (c.a x) := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := FiniteDimensional.completeSpace ℝ (B × V)
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold 𝓘(ℝ,B × V) (minSmoothness ℝ 2) X := by
    rw [hmin]; infer_instance
  have hf := c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)
  have hg := c.backward.contMDiffAt (c.a.open_target.mem_nhds (c.a.map_source c.mem))
  have h := mpullback_mlieBracket (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
    (f := ⇑c.a) (x₀ := x) (V := axis c H a) (W := axis c H b)
    (axis_diff c H a) (axis_diff c H b) hf (by rw [hmin]; simp)
  have he := h.trans ((pull_axis c H a).mlieBracket_vectorField_eq (pull_axis c H b))
  change (realD (B × V) (B × V) c.a x).inverse
    (mlieBracket 𝓘(ℝ,B × V) (axis c H a) (axis c H b) (c.a x)) =
      curvatureAxis H r a b x at he
  rw [inverse c c.mem] at he
  have hri := realD_left_inv c.a.symm (c.a.map_source c.mem) (hg.mdifferentiableAt (by simp))
    (by rw [c.a.left_inv c.mem]; exact hf.mdifferentiableAt (by simp))
  rw [c.a.left_inv c.mem] at hri
  let U (a : B) (z : B × V) : TangentSpace 𝓘(ℝ,B × V) z := axis c H a z
  have ee := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × V)
    (V := U a) (W := U b) (s := Set.univ)
  rw [lieBracketWithin_univ] at ee
  exact ((congrArg (realD (B × V) (B × V) c.a x) he.symm).trans (hri _)).trans (congrFun ee _)

variable (F : SmoothMorphism P Q) (G : RealConnection B W Q.f)
  (d : AdaptedSmooth Q (F.map x) r)

/-- The given morphism expressed in a pair of product charts. -/
def rep : B × V → B × W := d.a ∘ F.map ∘ c.a.symm

theorem rep_smooth :
    ContDiffAt ℝ ∞ (rep c F d) (c.a x) := by
  have ha := c.backward.contMDiffAt (c.a.open_target.mem_nhds (c.a.map_source c.mem))
  have hb := d.forward.contMDiffAt (d.a.open_source.mem_nhds d.mem)
  exact contMDiffAt_iff_contDiffAt.mp
    ((hb.comp x (F.smooth x)).comp_of_eq ha (c.a.left_inv c.mem))

theorem rep_value : rep c F d (c.a x) = d.a (F.map x) := by
  simp only [rep, Function.comp_apply, c.a.left_inv c.mem]

theorem rep_deriv {z : X} (hz : z ∈ c.a.source) (hd : F.map z ∈ d.a.source) (v : B × V) :
    fderiv ℝ (rep c F d) (c.a z) v = realD (B × W) (B × W) d.a (F.map z)
      (realD (B × V) (B × W) F.map z (realD (B × V) (B × V) c.a.symm (c.a z) v)) := by
  have hc := (c.backward.contMDiffAt
    (c.a.open_target.mem_nhds (c.a.map_source hz))).mdifferentiableAt (by simp)
  have hf := F.smooth.mdifferentiable (by simp) z
  have ht := (d.forward.contMDiffAt (d.a.open_source.mem_nhds hd)).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) (d.a ∘ F.map) (c.a.symm (c.a z)) := by
    rw [c.a.left_inv hz]
    exact ht.comp z hf
  change fderiv ℝ ((d.a ∘ F.map) ∘ c.a.symm) _ _ = _
  rw [← realD_model, realD_comp _ h₁ hc, c.a.left_inv hz, realD_comp z ht hf]
  rfl

theorem rep_injective (hi : F.FiberImmersion) :
    Function.Injective (fderiv ℝ (rep c F d) (c.a x)) := by
  have hc := (c.backward.contMDiffAt
    (c.a.open_target.mem_nhds (c.a.map_source c.mem))).mdifferentiableAt (by simp)
  have ha := (c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)).mdifferentiableAt (by simp)
  have ht := (d.forward.contMDiffAt (d.a.open_source.mem_nhds d.mem)).mdifferentiableAt (by simp)
  have hu := (d.backward.contMDiffAt
    (d.a.open_target.mem_nhds (d.a.map_source d.mem))).mdifferentiableAt (by simp)
  have h₁ := realD_left_inv c.a.symm (c.a.map_source c.mem) hc
    (by rw [c.a.left_inv c.mem]; exact ha)
  intro a b hab
  rw [rep_deriv c F d c.mem d.mem, rep_deriv c F d c.mem d.mem] at hab
  exact h₁.injective (F.immersion hi x ((realD_left_inv d.a d.mem ht hu).injective hab))

theorem related (h : F.IsFlat (realHorizontal P H) (realHorizontal Q G)) (a : B) :
    Descent.Related ℝ (rep c F d) (axis c H a) (axis d G a) (c.a x) := by
  have hv : ContinuousAt (F.map ∘ c.a.symm) (c.a x) :=
    F.smooth.continuous.continuousAt.comp (c.a.symm.continuousAt (c.a.map_source c.mem))
  have hm : (F.map ∘ c.a.symm) (c.a x) ∈ d.a.source := by
    rw [Function.comp_apply, c.a.left_inv c.mem]
    exact d.mem
  filter_upwards [c.a.open_target.eventually_mem (c.a.map_source c.mem),
    hv.eventually (d.a.open_source.eventually_mem hm)] with t ht hd
  let z := c.a.symm t
  have hz : z ∈ c.a.source := c.a.map_target ht
  have hd' : F.map z ∈ d.a.source := hd
  have hp : c.a z = t := c.a.right_inv ht
  have hl : realD (B × V) (B × W) F.map z (horizontalAxis H r a z) =
      horizontalAxis G r a (F.map z) := by
    unfold horizontalAxis
    rw [F.over_apply]
    exact h z _
  have he : rep c F d (c.a z) = d.a (F.map z) := by
    simp only [rep, Function.comp_apply, c.a.left_inv hz]
  suffices fderiv ℝ (rep c F d) (c.a z) (axis c H a (c.a z)) =
      axis d G a (rep c F d (c.a z)) by rw [hp] at this; exact this
  rw [rep_deriv c F d hz hd', push_axis c H hz, hl, he]
  exact congrArg (fun z => realD (B × W) (B × W) d.a z (horizontalAxis G r a z))
    (d.a.left_inv hd').symm

include c d in
/-- Curvature naturality, including the case of nonzero curvature. -/
theorem naturality (hi : F.FiberImmersion)
    (h : F.IsFlat (realHorizontal P H) (realHorizontal Q G)) (a b : B) :
    F.d x (curvatureAxis H r a b x) = curvatureAxis G r a b (F.map x) := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  have hm := rep_value c F d
  have ht : rep c F d (c.a x) ∈ d.a.target := hm.symm ▸ d.a.map_source d.mem
  have hb := Descent.bracket_related (rep_smooth c F d) (rep_injective c F d hi)
    (smooth d G ht a) (smooth d G ht b) (related c H F G d h a) (related c H F G d h b)
  rw [hm, ← curvature c H a b, ← curvature d G a b, rep_deriv c F d c.mem d.mem] at hb
  have hc := (c.backward.contMDiffAt
    (c.a.open_target.mem_nhds (c.a.map_source c.mem))).mdifferentiableAt (by simp)
  have ha := (c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)).mdifferentiableAt (by simp)
  have hf := (d.forward.contMDiffAt (d.a.open_source.mem_nhds d.mem)).mdifferentiableAt (by simp)
  have hu := (d.backward.contMDiffAt
    (d.a.open_target.mem_nhds (d.a.map_source d.mem))).mdifferentiableAt (by simp)
  have hv := realD_left_inv c.a c.mem ha hc (curvatureAxis H r a b x)
  exact (congrArg (realD (B × V) (B × W) F.map x) hv.symm).trans
    ((realD_left_inv d.a d.mem hf hu).injective hb)

end FlatCoordinates

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

/-- Naturality of the manifold curvature for every base chart. -/
theorem induced_curvature (hi : F.FiberImmersion)
    (h : F.IsFlat (realHorizontal P H) (realHorizontal Q G))
    (r : S) (x : X) (hx : P.f x ∈ (chartAt B r).source) (a b : B) :
    F.d x (curvatureAxis H r a b x) = curvatureAxis G r a b (F.map x) := by
  obtain ⟨c⟩ := FlatCoordinates.adapted (P := P) hx
  have hz : Q.f (F.map x) ∈ (chartAt B r).source := by rw [F.over_apply]; exact hx
  obtain ⟨d⟩ := FlatCoordinates.adapted (P := Q) hz
  exact FlatCoordinates.naturality c H F G d hi h a b

theorem induced_flat (hi : F.FiberImmersion)
    (h : F.IsFlat (realHorizontal P H) (realHorizontal Q G))
    (hg : FlatConnection (P := Q) G) : FlatConnection (P := P) H := by
  intro r x hx a b
  apply F.immersion hi x
  have hz : Q.f (F.map x) ∈ (chartAt B r).source := by rw [F.over_apply]; exact hx
  exact (F.induced_curvature H G hi h r x hx a b).trans ((hg r _ hz a b).trans (map_zero _).symm)

/-- Proposition 6.8(ii). For a flat ambient connection the normal equation
is equivalent to existence of a unique induced flat Ehresmann connection. -/
theorem flatTangent_iff_flat_connection (hi : F.FiberImmersion) (hg : FlatConnection (P := Q) G) :
    F.FlatTangent (realHorizontal Q G) ↔
      ∃! H : RealConnection B V P.f, F.IsFlat (realHorizontal P H) (realHorizontal Q G) ∧
        FlatConnection (P := P) H := by
  constructor
  · intro ht
    obtain ⟨H,h,hu⟩ := (F.flatTangent_iff_connection G hi).mp ht
    exact ⟨H, ⟨h,F.induced_flat H G hi h hg⟩, fun L hL => hu L hL.1⟩
  · rintro ⟨H,⟨h,_⟩,_⟩ x a
    let b := bundleD (B := B) (V := V) P.f x a
    have hv : a - H.lift x b ∈ verticalSpace B V P.f x := by
      rw [LinearMap.mem_ker, map_sub, H.right, sub_self]
    exact ⟨⟨_,hv⟩, by change _ = F.d x (a - H.lift x b); rw [map_sub, ← h x]; rfl⟩

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
