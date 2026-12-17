import ComplexFiberBundle.Geometry.HodgeVariation.CentralDirection
import ComplexFiberBundle.Geometry.HodgeVariation.MovingCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.KodairaSpencerCoordinates

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

namespace DiskMotion.LocalDirections

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}


variable {A : Type*}

/-- A refinement of the moving coordinate cover. -/
structure Refinement (P : LocalDirections D J) (A : Type*) where
  idx : A → ι ⊕ J
  V : A → Set X
  incl : ∀ i, V i ⊆ P.domain (idx i)
  op : ∀ i, IsOpen (V i)
  all : ∀ x, ∃ i, x ∈ V i

namespace Refinement

variable (R : P.Refinement A)

/-- First-order lifts on a cover using the same relative coordinates
as the deformation, with possibly smaller domains. -/
structure Lifts (u : J → ℂ) (w : A → X → ℂ) : Prop where
  hol : ∀ a x, x ∈ R.V a →
    AnalyticAt ℂ (w a ∘ (D.e (P.center (R.idx a))).symm) (D.e (P.center (R.idx a)) x)
  eq : ∀ a b x, x ∈ R.V a → x ∈ R.V b →
    w b x = P.cover.velocity (R.idx b) x u +
      D.frame (P.center (R.idx b)) (P.center (R.idx a)) x *
        (w a x - P.cover.velocity (R.idx a) x u)

def pick (x : X) := (R.all x).choose

def recover (u : J → ℂ) (w : A → X → ℂ) (r : ι ⊕ J) (x : X) :=
  P.cover.velocity r x u +
    D.frame (P.center r) (P.center (R.idx (R.pick x))) x *
      (w (R.pick x) x - P.cover.velocity (R.idx (R.pick x)) x u)

variable {R} {w : A → X → ℂ}

theorem Lifts.value (h : R.Lifts u w) {x : X} {r : ι ⊕ J} (hr : x ∈ P.domain r)
    {a : A} (ha : x ∈ R.V a) :
    R.recover u w r x =
      P.cover.velocity r x u +
        D.frame (P.center r) (P.center (R.idx a)) x *
          (w a x - P.cover.velocity (R.idx a) x u) := by
  have hx : x ∈ R.V (R.pick x) := (R.all x).choose_spec
  unfold recover
  rw [h.eq a _ x ha hx,add_sub_cancel_left,← mul_assoc,
    D.frame_comp _ _ _ (center_source _ hr) (center_source _ (R.incl _ hx))
      (center_source _ (R.incl _ ha))]

theorem Lifts.hol_recover (h : R.Lifts u w) (r : ι ⊕ J) (x : X)
    (hr : x ∈ P.domain r) :
    AnalyticAt ℂ (R.recover u w r ∘ (D.e (P.center r)).symm) (D.e (P.center r) x) := by
  obtain ⟨a,ha⟩ := R.all x
  let s := R.idx a
  let i := P.center r
  let j := P.center s
  have hs : x ∈ P.domain s := R.incl _ ha
  have hi : x ∈ (D.e i).source := center_source _ hr
  have hj : x ∈ (D.e j).source := center_source _ hs
  have hn : ∀ᶠ z in 𝓝 (D.e i x), z ∈ (D.e i).target ∧
      (D.e i).symm z ∈ P.domain r ∧ (D.e i).symm z ∈ R.V a := by
    have hm : P.domain r ∩ R.V a ∈ 𝓝 ((D.e i).symm (D.e i x)) := by
      rw [(D.e i).left_inv hi]
      exact ((P.cover.op r).inter (R.op a)).mem_nhds ⟨hr,ha⟩
    exact inter_mem ((D.e i).open_target.mem_nhds ((D.e i).map_source hi))
      (((D.e i).continuousAt_symm ((D.e i).map_source hi)).preimage_mem_nhds hm)
  by_cases he : r = s
  · subst r
    apply (h.hol a x ha).congr
    filter_upwards [hn] with z hz
    simp only [Function.comp_apply]
    rw [h.value hz.2.1 hz.2.2,D.frame_self _ (center_source _ hz.2.1),one_mul,
      add_sub_cancel]
  have hw := D.analytic i j hi hj
  have hj' : AnalyticAt ℂ (D.w j i) (D.w i j (D.e i x)) := by
    rw [show D.w i j (D.e i x) = D.e j x from congrArg (D.e j) ((D.e i).left_inv hi)]
    exact D.analytic j i hj hi
  have hg : AnalyticAt ℂ (D.g i j) (D.e i x) :=
    hj'.deriv.comp (f := D.w i j) hw
  have ha' : AnalyticAt ℂ (w a ∘ (D.e j).symm) (D.w i j (D.e i x)) := by
    rw [CurveDisks.w,Function.comp_apply,(D.e i).left_inv hi]
    exact h.hol a x ha
  have hp : AnalyticAt ℂ (P.cover.p s) (D.w i j (D.e i x)) := by
    rw [CurveDisks.w,Function.comp_apply,(D.e i).left_inv hi]
    exact P.cover.overlap _ _ (Ne.symm he) x hs hr
  have h₁ : AnalyticAt ℂ (fun t => P.cover.l r u * P.cover.p r t) (D.e i x) :=
    analyticAt_const.mul (P.cover.overlap _ _ he x hr hs)
  have h₂ : AnalyticAt ℂ (fun t => (w a ∘ (D.e j).symm) t -
      P.cover.l s u * P.cover.p s t) (D.w i j (D.e i x)) :=
    ha'.sub (analyticAt_const.mul hp)
  apply (h₁.add (hg.mul (h₂.comp hw))).congr
  filter_upwards [hn] with z hz
  have hy : (D.e j).symm (D.w i j z) = (D.e i).symm z :=
    (D.e j).left_inv (center_source _ (R.incl _ hz.2.2))
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
  rw [h.value hz.2.1 hz.2.2,hy]
  symm
  change P.cover.l r u * P.cover.p r (D.e i ((D.e i).symm z)) + _ = _
  rw [(D.e i).right_inv hz.1]
  rfl

theorem Lifts.trivial (h : R.Lifts u w) (T : P.cover.Embeddings) :
    P.Trivial T u (R.recover u w) := by
  refine ⟨h.hol_recover,?_⟩
  intro r s x hr hs
  unfold center
  rw [T.variation _ _ hr hs]
  have hx : x ∈ R.V (R.pick x) := (R.all x).choose_spec
  unfold recover center
  have he := D.frame_comp _ _ _ (center_source _ hs)
    (center_source _ hr) (center_source _ (R.incl _ hx))
  unfold center at he
  rw [add_sub_cancel_left,← mul_assoc,he]

end Refinement

end DiskMotion.LocalDirections

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

namespace DiskMotion.LocalDirections

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}


variable [T2Space X] [Fintype ι]

theorem Trivial.vanish (h : P.Trivial T u v)
    (L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    u = 0 ∧ ∀ r x, x ∈ P.domain r → v r x = 0 := by
  have hu := h.direction_zero L hL
  subst u
  refine ⟨rfl,?_⟩
  have hz : h.diskCorrection = 0 := by
    have hz' : L (h.diskCorrection,0) = 0 := by
      rw [hL]
      simp [h.coboundary]
    exact congrArg Prod.fst (L.injective (hz'.trans (map_zero L).symm))
  intro r x hx
  let i := P.center r
  have hi : x ∈ (D.e i).source := center_source _ hx
  have hd : D.e i x ∈ Disk := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
      (show D.e i x ∈ ball (0:ℂ) (1/4) from (P.cover.incl r hx).2)
  have he := h.eval_diskCorrection i hd
  rw [hz,correction,(D.e i).left_inv hi,h.local_field hi hx,D.frame_self _ hi] at he
  simpa [discrepancy,Cover.velocity] using he.symm

theorem Refinement.Lifts.vanish {A : Type*} {R : P.Refinement A} {w : A → X → ℂ}
    (h : R.Lifts u w) (T : P.cover.Embeddings)
    (L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    u = 0 ∧ ∀ a x, x ∈ R.V a → w a x = 0 := by
  obtain ⟨hu,hw⟩ := (h.trivial T).vanish L hL
  refine ⟨hu,?_⟩
  intro a x hx
  have hr := R.incl _ hx
  have he := hw _ x hr
  rw [h.value hr hx,D.frame_self _ (center_source _ hr),one_mul,add_sub_cancel] at he
  exact he

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking

/-- A concrete deformation of an arbitrary compact high-genus curve
with no infinitesimal isomorphism to the constant family in a nonzero
parameter direction, even on refinements of the moving charts. -/
theorem moving_charts_injective [CompactSpace X] (D : CurveDisks X ι)
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (T : P.cover.Embeddings)
      (β : Module.Basis I ℂ D.tangentAtlas.H1),
      (∀ k, D.classMap (P.a k) = β k) ∧
      (∀ u v, P.Trivial T u v → u = 0 ∧ ∀ r x, x ∈ P.domain r → v r x = 0) ∧
      (∀ {A : Type*} (R : P.Refinement A) u w, R.Lifts u w →
        u = 0 ∧ ∀ a x, x ∈ R.V a → w a x = 0) ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (P.a i)) := by
  obtain ⟨P,T,β,hβ,_,_,_,L,hL⟩ := moving_chart_system D h hg h2
  exact ⟨P,T,β,hβ,fun _ _ hl => hl.vanish L hL,
    fun _ _ _ hl => hl.vanish T L hL,L,hL⟩

end DiskMotion.LocalDirections

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPoints SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]
  (T : M.Embeddings)


theorem central_chart (i : κ) (x : Fiber T.projection T.origin) :
    T.fiberChart i T.origin x = D.e (M.index i) x.val.2 := by
  change (T.chart i (0,x.val.2)).2 = _
  rw [T.formula,map_zero,zero_mul,add_zero]

theorem central_inverse_germ (i : κ) {x : X} (hx : x ∈ M.U i) :
    (T.fiberChart i T.origin).symm =ᶠ[𝓝 (D.e (M.index i) x)]
      (T.includeFiber T.origin) ∘ (D.e (M.index i)).symm := by
  let e := D.e (M.index i)
  have hi : x ∈ e.source := (M.incl i hx).1
  have hm : M.U i ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hi]
    exact (M.op i).mem_nhds hx
  filter_upwards [e.open_target.mem_nhds (e.map_source hi),
    (e.continuousAt_symm (e.map_source hi)).preimage_mem_nhds hm] with z hz hy
  have ht : T.includeFiber T.origin (e.symm z) ∈ (T.fiberChart i T.origin).source := hy
  have he := (T.fiberChart i T.origin).left_inv ht
  rw [T.central_chart] at he
  change (T.fiberChart i T.origin).symm (e (e.symm z)) = _ at he
  rw [e.right_inv hz] at he
  exact he

theorem central_deriv (i j : κ) (x : Fiber T.projection T.origin) (hi : x.val.2 ∈ M.U i) :
    deriv (T.fiberChart j T.origin ∘ (T.fiberChart i T.origin).symm)
      (T.fiberChart i T.origin x) = D.frame (M.index j) (M.index i) x.val.2 := by
  rw [T.central_chart]
  have he : T.fiberChart j T.origin ∘ (T.fiberChart i T.origin).symm
      =ᶠ[𝓝 (D.e (M.index i) x.val.2)] D.w (M.index i) (M.index j) := by
    filter_upwards [T.central_inverse_germ i hi] with z hz
    rw [Function.comp_apply,hz,T.central_chart]
    rfl
  exact he.deriv_eq

def changeD (i j : κ) (x : X) : (B × ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ B ℂ).comp
    (fderiv ℂ (T.changeMap i j) (0,D.e (M.index i) x))

def parameterPart (i j : κ) (x : X) : B →L[ℂ] ℂ :=
  (T.changeD i j x).comp (ContinuousLinearMap.inl ℂ B ℂ)

variable [CompleteSpace B]

theorem changeD_apply (i j : κ) {x : X} (hi : x ∈ M.U i) (hj : x ∈ M.U j)
    (u : B) (z : ℂ) :
    T.changeD i j x (u,z) = M.velocity j x u +
      D.frame (M.index j) (M.index i) x * (z - M.velocity i x u) :=
  congrArg Prod.snd (T.variation i j hi hj u z)

theorem parameterPart_apply (i j : κ) {x : X} (hi : x ∈ M.U i) (hj : x ∈ M.U j)
    (u : B) (z : ℂ) :
    T.parameterPart i j x u + D.frame (M.index j) (M.index i) x * z =
      M.velocity j x u + D.frame (M.index j) (M.index i) x * (z - M.velocity i x u) := by
  change T.changeD i j x (u,0) + _ = _
  rw [T.changeD_apply i j hi hj]
  ring

theorem presentation_transition (m : S ≃ₜ X) (i j : κ)
    (x : Fiber T.projection T.origin) (hi : x.val.2 ∈ M.U i) (hj : x.val.2 ∈ M.U j) :
    ∃ G : B × ℂ → ℂ, ∃ L : B × ℂ →L[ℂ] ℂ,
      HasStrictFDerivAt G L (T.origin.val,T.fiberChart i T.origin x) ∧
      (∀ u z, L (u,z) = T.parameterPart i j x.val.2 u +
        deriv (T.fiberChart j T.origin ∘ (T.fiberChart i T.origin).symm)
          (T.fiberChart i T.origin x) * z) ∧
      ∀ᶠ z : T.base × S in 𝓝 (T.origin,m.symm x.val.2),
        G (z.1.val,coordinate (T.curveFamily m) (T.fiberChart i) z) =
          coordinate (T.curveFamily m) (T.fiberChart j) z := by
  refine ⟨Prod.snd ∘ T.changeMap i j,T.changeD i j x.val.2,?_,?_,?_⟩
  · have ha := T.analytic_transition i j T.zero hi hj
    rw [T.formula,map_zero,zero_mul,add_zero] at ha
    rw [T.central_chart]
    exact (ContinuousLinearMap.snd ℂ B ℂ).hasStrictFDerivAt.comp _ ha.hasStrictFDerivAt
  · intro u z
    rw [T.central_deriv i j x hi,T.changeD_apply i j hi hj,T.parameterPart_apply i j hi hj]
  · have hm : ∀ᶠ z : T.base × S in 𝓝 (T.origin,m.symm x.val.2), m z.2 ∈ M.U i := by
      have h : m (m.symm x.val.2) ∈ M.U i := by rwa [m.apply_symm_apply]
      exact (m.continuous.comp continuous_snd).continuousAt
        (x := (T.origin,m.symm x.val.2)) ((M.op i).mem_nhds h)
    filter_upwards [hm] with z hz
    change (T.chart j ((T.chart i).symm (z.1.val,(T.chart i (z.1.val,m z.2)).2))).2 =
      (T.chart j (z.1.val,m z.2)).2
    rw [T.chart_pair,(T.chart i).left_inv (T.mem_chart _ _ hz)]


/-- Relative coordinates at the origin indexed by all points of the
actual central fiber. -/
def presentation (m : S ≃ₜ X) : Presentation (T.curveFamily m) T.origin where
  e := fun i => T.fiberChart (M.pick i.val.2)
  center := fun _ => rfl
  source := fun i x hx => T.moving_source m (M.pick i.val.2) T.origin (x := x.val.2) hx
  target := fun i x hx => T.moving_target m (M.pick i.val.2) T.origin (x := x.val.2) hx
  basePart := fun i j x => T.parameterPart (M.pick i.val.2) (M.pick j.val.2) x.val.2
  transition := fun i j x hi hj => T.presentation_transition m (M.pick i.val.2)
    (M.pick j.val.2) x hi hj

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
end

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPoints SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]
  (T : M.Embeddings)


open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

variable {J : Type} [Fintype J] (P : LocalDirections D J)
  (E : P.cover.Embeddings) (m : S ≃ₜ X)

def chosen : P.Refinement X where
  idx := P.cover.pick
  V := fun x => P.cover.U (P.cover.pick x)
  incl := fun _ => Subset.rfl
  op := fun _ => P.cover.op _
  all := fun x => ⟨x,P.cover.pick_mem x⟩

theorem chosen_lifts {u : J → ℂ} {v : (E.curveFamily m E.origin).X →
    (E.curveFamily m E.origin).X → ℂ} (h : (E.presentation m).Linearized u v) :
    (chosen P).Lifts u (fun a x => v (E.includeFiber E.origin a) (E.includeFiber E.origin x)) := by
  constructor
  · intro a x hx
    let i := P.cover.pick a
    let I := E.includeFiber E.origin a
    let y := E.includeFiber E.origin x
    have h₁ : AnalyticAt ℂ (v I ∘ (E.fiberChart i E.origin).symm)
        (E.fiberChart i E.origin y) := h.1 I y hx
    rw [E.central_chart] at h₁
    apply h₁.congr
    filter_upwards [E.central_inverse_germ i (x := x) hx] with z hz
    exact congrArg (v I) hz
  · intro a b x hx hy
    let i := P.cover.pick a
    let j := P.cover.pick b
    let I := E.includeFiber E.origin a
    let K := E.includeFiber E.origin b
    let y := E.includeFiber E.origin x
    have he : E.parameterPart i j x u +
        deriv (E.fiberChart j E.origin ∘ (E.fiberChart i E.origin).symm)
          (E.fiberChart i E.origin y) * v I y = v K y := h.2 I K y hx hy
    rw [E.central_deriv i j y hx] at he
    exact he.symm.trans (E.parameterPart_apply i j hx hy _ _)

variable [T2Space X] [Fintype ι]

theorem injectiveKS
    (L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    (E.presentation m).InjectiveKS := by
  intro u v h
  exact ((chosen_lifts P E m h).vanish E L hL).1

/-- Every compact smooth marked complex curve of genus at least two
admits an actual family with injective Kodaira–Spencer map in the
relative coordinates used in the comparison theorem. -/
theorem family_with_injectiveKS [CompactSpace X] (D : CurveDisks X ι)
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) (m : S ≃ₜ X) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (E : P.cover.Embeddings),
      HolomorphicMap (E.includeFiber E.origin) ∧
      HolomorphicMap (E.includeFiber E.origin).symm ∧
      MovingCharts (E.curveFamily m) ∧ (E.presentation m).InjectiveKS ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (P.a i)) := by
  obtain ⟨P,E,_,_,_,_,_,L,hL⟩ := moving_chart_system D h hg h2
  exact ⟨P,E,E.central_forward,E.central_inverse,E.moving_charts m,
    injectiveKS P E m L hL,L,hL⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
end
