import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultInvolutive
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCurvatures
import NonlinearBKNMorphism.Geometry.Coupling.ClosedCartan

/-!
# Involutivity of the Dolbeault plane from the horizontal (0,2) equation

The lifting condition controls every bracket with a vertical argument.
For two horizontal lifts the bracket defect is the horizontal curvature
combination in the (0,2) equation. Tensoriality then gives involutivity
of the full plane on arbitrary smooth section germs.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global Filter Set VectorField GeometricData
open DolbeaultModel ComplexCoordinates Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open ComplexFiberBundle.Geometry.HodgeVariation
open NonlinearHodge.PaperGeometry.ComplexConnections

open private tangentAction_double smoothTangentDouble_iff existsHalfVector from
  NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultAffineSpace
open private Global.coord Global.coord_back Global.bracket_coord from
  NonlinearBKNMorphism.Geometry.Coupling.ClosedCartan

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {D : QuotientDbar P} {θ : AlmostHiggsField P} {x : X}

local instance pseudoFlatBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "M" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "A" => antiPlane P D

set_option maxHeartbeats 950000

namespace DolbeaultAxes

private theorem anti_le (y : X) : P.T01 y ≤ antiPlane P D y := by
  intro a ha
  refine ⟨0,?_⟩
  rw [map_zero]
  exact ((Submodule.Quotient.mk_eq_zero _).mpr ha).symm

private def vertical (D : QuotientDbar P) (W : (t : X) → P.T01 t) (t : X) :
    antiPlane P D t := ⟨(W t).val,anti_le t (W t).property⟩

private theorem smooth_double {L : (y : X) → ComplexTangent B V y}
    (h : SmoothComplexAt B V L x) :
    SmoothComplexAt B V (fun y => L y + L y) x :=
  ⟨(smoothTangentDouble_iff B V (fun y => vr (L y)) x).mpr h.1,
   (smoothTangentDouble_iff B V (fun y => vi (L y)) x).mpr h.2⟩

private theorem vertical_bracket (hl : Lifting D)
    {W : (t : X) → P.T01 t} {L : (t : X) → A t}
    (hw : SmoothComplexAt B V (fun t => (W t).val) x)
    (hs : SmoothComplexAt B V (fun t => (L t).val) x)
    (b : S → B)
    (he : ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y).val = dbarLift P D y (baseBar (b (P.f y)))) :
    RepresentsBracket P D (vertical D W) L x := by
  obtain ⟨u,hu⟩ := hl x (fun s => b s + b s)
    (fun y => (L y).val + (L y).val) (smooth_double hs) (by
      filter_upwards [he] with y hy
      rw [map_add,hy,map_add,map_add])
    (fun y => W y + W y) (smooth_double hw)
  obtain ⟨t,ht⟩ := existsHalfVector u
  refine ⟨⟨t.val,anti_le x t.property⟩,?_⟩
  intro g hg
  have h := hu g hg
  have twice (a b : (t : X) → ComplexTangent B V t) :
      fieldAction B V (fun y => a y + a y) (fieldAction B V (fun y => b y + b y) g) x =
      complexifiedScalarD B V x (a x) (fun y => complexifiedScalarD B V y (b y) g) := by
    have hb : fieldAction B V (fun y => b y + b y) g =
        fun y => complexifiedScalarD B V y (b y) g :=
      funext fun y => tangentAction_double B V y (b y) g
    rw [hb]
    exact tangentAction_double B V x (a x) _
  simp only [ht,Submodule.coe_add,tangentAction_double,twice] at h
  exact h

private def lift (hd : InducesDbar P H D) (r : S) (a : B) (t : X) : A t :=
  let b := baseAxis r a (P.f t)
  ⟨vec (H.lift t b) (H.lift t (Complex.I • b)),⟨baseBar b,(hd t (baseBar b)).symm⟩⟩

omit [T2Space S] [SecondCountableTopology S] in
private theorem axis_id (s : S) (a : B) : axisCoord s a = a :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) a

private theorem lift_imag (hd : InducesDbar P H D) (r : S) (a : B)
    (h : P.f x ∈ (chartAt B r).source) :
    vi (lift hd r a x).val = horizontalAxis H r (Complex.I • a) x := by
  have hh := AdaptedCoordinates.axis_I r (P.f x) h a
  rw [axis_id,axis_id] at hh
  exact congrArg (H.lift x) hh.symm

private theorem lift_smooth (hd : InducesDbar P H D) (r : S)
    (hx : P.f x ∈ (chartAt B r).source) (a : B) :
    SmoothComplexAt B V (fun y => (lift hd r a y).val) x := by
  have h (b : B) : SmoothTangentAt B V (horizontalAxis H r b) x :=
    (ConnectionFields.section_iff _ _).mpr (horizontal_smooth (P := P) (K := H) hx b)
  refine ⟨h a,?_⟩
  unfold SmoothTangentAt
  apply (h (Complex.I • a)).congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.preimage_mem_nhds
    ((chartAt B r).open_source.mem_nhds hx)] with y hy
  exact congrArg (chartD B V x y) (lift_imag hd r a hy)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]
  [T2Space X] [SecondCountableTopology X] in
private theorem read_coord (U : (y : X) → RealT B V y) (x : X) :
    DolbeaultModel.read x U =ᶠ[𝓝 (chartAt (B × V) x x)] Global.coord x U := by
  have hx := (chartAt (B × V) x).map_source (mem_chart_source _ _)
  filter_upwards [(chartAt (B × V) x).open_target.eventually_mem hx] with z hz
  have h := Global.coord_back U hz
  unfold DolbeaultModel.read
  rw [← h]
  exact chart_right x hz _

private theorem lift_commutator (hd : InducesDbar P H D) (x : X) (a b : B) :
    commutator P D x (lift hd (P.f x) a) (lift hd (P.f x) b) (chartAt (B × V) x x) =
      (curvatureAxis H (P.f x) a b x - curvatureAxis H (P.f x) (Complex.I • a) (Complex.I • b) x,
       curvatureAxis H (P.f x) a (Complex.I • b) x + curvatureAxis H (P.f x) (Complex.I • a) b x) := by
  let e := chartAt (B × V) x
  let r := P.f x
  let R (a : B) := Global.coord x (horizontalAxis H r a)
  have h₁ (v : B) : rCoord P D x (lift hd r v) =ᶠ[𝓝 (e x)] R v :=
    read_coord (horizontalAxis H r v) x
  have h₂ (v : B) : iCoord P D x (lift hd r v) =ᶠ[𝓝 (e x)] R (Complex.I • v) := by
    apply EventuallyEq.trans _ (read_coord (horizontalAxis H r (Complex.I • v)) x)
    have hn : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv (mem_chart_source _ _)] using
        (e.continuousAt_symm (e.map_source (mem_chart_source _ _))).tendsto
    filter_upwards [hn.eventually ((P.smooth x).continuousAt.eventually
      ((chartAt B r).open_source.eventually_mem (mem_chart_source B r)))] with z hz
    exact congrArg (realD M M e (e.symm z)) (lift_imag hd r v hz)
  have h₃ (u v : B) : curvatureAxis H r u v x = lieBracket ℝ (R u) (R v) (e x) :=
    Global.bracket_coord x _ _
  change bracketPair (rCoord P D x (lift hd r a)) (iCoord P D x (lift hd r a))
    (rCoord P D x (lift hd r b)) (iCoord P D x (lift hd r b)) (e x) = _
  rw [h₃,h₃,h₃,h₃]
  simp only [bracketPair,lieBracket,(h₁ a).fderiv_eq (𝕜 := ℝ),(h₁ b).fderiv_eq (𝕜 := ℝ),
    (h₂ a).fderiv_eq (𝕜 := ℝ),(h₂ b).fderiv_eq (𝕜 := ℝ),(h₁ a).eq_of_nhds,
    (h₁ b).eq_of_nhds,(h₂ a).eq_of_nhds,(h₂ b).eq_of_nhds]
  rfl

private theorem center_read (x : X) (a : (t : X) → A t) :
    rCoord P D x a (chartAt (B × V) x x) = vr (a x).val := by
  unfold rCoord DolbeaultModel.read
  rw [(chartAt (B × V) x).left_inv (mem_chart_source _ _)]
  exact DFunLike.congr_fun (mfderiv_extChartAt_self (I := IX) (x := x)) _

private theorem center_j (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P)
    (x : X) (v : M) : j P D x (chartAt (B × V) x x) v = Sections.inducedJ P D x v := by
  let c := chartAt (B × V) x
  have h : realD M M c x = ContinuousLinearMap.id ℝ M :=
    mfderiv_extChartAt_self (I := IX) (x := x)
  have ht := chart_left x (mem_chart_source M x) v
  change realD M M c.symm (c x) (realD M M c x v) = v at ht
  rw [h,ContinuousLinearMap.id_apply] at ht
  change realD M M c (c.symm (c x)) (Sections.inducedJ P D (c.symm (c x))
    (realD M M c.symm (c x) v)) = _
  rw [c.left_inv (mem_chart_source _ _),ht,h]
  rfl

private theorem horizontal_bracket (hd : InducesDbar P H D)
    (hh : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
      curvatureAxis H r a b y - curvatureAxis H r (Complex.I • a) (Complex.I • b) y +
        (inducedJ P H).J y (curvatureAxis H r (Complex.I • a) b y +
          curvatureAxis H r a (Complex.I • b) y) = 0)
    (x : X) (a b : B) :
    RepresentsBracket P D (lift hd (P.f x) a) (lift hd (P.f x) b) x := by
  have hx := mem_chart_source M x
  have hs := mem_chart_source B (P.f x)
  rw [witness_iff P D x hx (lift_smooth hd _ hs a) (lift_smooth hd _ hs b),
    graph_iff (square P D x ((chartAt M x).map_source hx)),lift_commutator hd x a b,center_j]
  have h := hh (P.f x) x hs a b
  rw [inducedJ_eq_dolbeault H D hd,add_comm (curvatureAxis H _ (Complex.I • a) b x)] at h
  exact h

private def centerDefect (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P)
    (x : X) (u v : M) :=
  SliceNN.nijenhuis (j P D x) (chartAt (B × V) x x) u v

private theorem center_iff {a b : (y : X) → A y}
    (ha : SmoothComplexAt B V (fun t => (a t).val) x)
    (hb : SmoothComplexAt B V (fun t => (b t).val) x) :
    RepresentsBracket P D a b x ↔ centerDefect P D x (vr (a x).val) (vr (b x).val) = 0 := by
  rw [bracket_iff_nijenhuis P D x (mem_chart_source _ _) ha hb,center_read,center_read]
  rfl

private theorem vertical_defect (hl : Lifting D)
    (v : verticalSpace B V P.f x) {L : (t : X) → A t}
    (hs : SmoothComplexAt B V (fun t => (L t).val) x)
    (b : S → B)
    (he : ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y).val = dbarLift P D y (baseBar (b (P.f y)))) :
    centerDefect P D x v.val (vr (L x).val) = 0 := by
  obtain ⟨p,hp⟩ := ProductPatch.existsAt P x
  obtain ⟨w,hw⟩ := (p.vertLift_bijective hp).surjective v
  let W : (y : X) → P.T01 y := fun y =>
    ⟨vec (p.vertLift y w).val (P.J y (p.vertLift y w)).val, p.vertLift y w, rfl⟩
  have hu := p.smoothVert hp w
  have hz : SmoothComplexAt B V (fun t => (W t).val) x :=
    ⟨hu,P.smooth_J (fun y => p.vertLift y w) x hu⟩
  have h := (center_iff (a := vertical D W) hz hs).mp (vertical_bracket hl hz hs b he)
  rw [← hw]
  exact h

private theorem vv_defect (hl : Lifting D) (v w : verticalSpace B V P.f x) :
    centerDefect P D x v.val w.val = 0 := by
  obtain ⟨p,hp⟩ := ProductPatch.existsAt P x
  obtain ⟨u,hu⟩ := (p.vertLift_bijective hp).surjective w
  let W : (y : X) → P.T01 y := fun y =>
    ⟨vec (p.vertLift y u).val (P.J y (p.vertLift y u)).val, p.vertLift y u, rfl⟩
  have hr := p.smoothVert hp u
  have hs : SmoothComplexAt B V (fun t => (W t).val) x :=
    ⟨hr,P.smooth_J (fun y => p.vertLift y u) x hr⟩
  rw [← hu]
  apply vertical_defect hl v (L := vertical D W) hs (fun _ => 0)
  filter_upwards with y
  rw [map_zero,map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (W y).property

private theorem vh_defect (hd : InducesDbar P H D) (hl : Lifting D)
    (v : verticalSpace B V P.f x) (b : B) :
    centerDefect P D x v.val (H.lift x b) = 0 := by
  have h := vertical_defect hl v (L := lift hd (P.f x) b)
    (lift_smooth hd _ (mem_chart_source _ _) _) (baseAxis (P.f x) b)
    (Eventually.of_forall fun y => hd y (baseBar _))
  have e : baseAxis (P.f x) b (P.f x) = b := by
    have he := center_axis (P.f x) b
    rw [axis_id] at he
    exact he
  change centerDefect P D x v.val (H.lift x (baseAxis (P.f x) b (P.f x))) = 0 at h
  rwa [e] at h

private theorem hh_defect (hd : InducesDbar P H D)
    (hh : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
      curvatureAxis H r a b y - curvatureAxis H r (Complex.I • a) (Complex.I • b) y +
        (inducedJ P H).J y (curvatureAxis H r (Complex.I • a) b y +
          curvatureAxis H r a (Complex.I • b) y) = 0)
    (x : X) (a b : B) :
    centerDefect P D x (H.lift x a) (H.lift x b) = 0 := by
  have hs := mem_chart_source B (P.f x)
  have h := (center_iff (lift_smooth hd _ hs a) (lift_smooth hd _ hs b)).mp
    (horizontal_bracket hd hh x a b)
  have e (b : B) : baseAxis (P.f x) b (P.f x) = b := by
    have he := center_axis (P.f x) b
    rw [axis_id] at he
    exact he
  change centerDefect P D x (H.lift x (baseAxis (P.f x) a (P.f x)))
    (H.lift x (baseAxis (P.f x) b (P.f x))) = 0 at h
  rwa [e,e] at h

private theorem expand (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P)
    (x : X) (u u' v v' : M) :
    centerDefect P D x (u + u') (v + v') =
      centerDefect P D x u v + centerDefect P D x u v' -
      centerDefect P D x v u' + centerDefect P D x u' v' := by
  simp only [centerDefect,SliceNN.nijenhuis,map_add,add_apply,map_sub]
  abel

/-- The (0,2) equation alone controls the horizontal pair. All terms
containing vertical fields are accounted for by the lifting condition. -/
theorem bracketClosed_of_dbar (hd : InducesDbar P H D) (hl : Lifting D)
    (hh : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
      curvatureAxis H r a b y - curvatureAxis H r (Complex.I • a) (Complex.I • b) y +
        (inducedJ P H).J y (curvatureAxis H r (Complex.I • a) b y +
          curvatureAxis H r a (Complex.I • b) y) = 0) :
    BracketClosed B V (antiPlane P D) := by
  rw [bracketClosed_iff_mfderiv]
  intro a b x ha hb
  apply (center_iff ha hb).mpr
  let V₀ := verticalPart P H x
  let U₀ := bundleD (B := B) (V := V) P.f x
  have split (u : M) : (V₀ u).val + H.lift x (U₀ u) = u :=
    sub_add_cancel _ _
  let r := vr (a x).val
  let t := vr (b x).val
  let s₁ : M := (V₀ r).val
  let s₂ : M := (V₀ t).val
  let u₁ : M := H.lift x (U₀ r)
  let u₂ : M := H.lift x (U₀ t)
  have hs : centerDefect P D x (s₁+u₁) (s₂+u₂) = centerDefect P D x r t :=
    congrArg₂ (centerDefect P D x) (show s₁ + u₁ = r from split r)
      (show s₂ + u₂ = t from split t)
  have vv : centerDefect P D x s₁ s₂ = 0 := vv_defect hl (V₀ r) (V₀ t)
  have vh : centerDefect P D x s₁ u₂ = 0 := vh_defect hd hl (V₀ r) (U₀ t)
  have hv : centerDefect P D x s₂ u₁ = 0 := vh_defect hd hl (V₀ t) (U₀ r)
  have hh' : centerDefect P D x u₁ u₂ = 0 := hh_defect hd hh x (U₀ r) (U₀ t)
  refine hs.symm.trans ((expand P D x s₁ u₁ s₂ u₂).trans ?_)
  rw [vv,vh,hv,hh',add_zero,sub_zero,add_zero]

end DolbeaultAxes

/-- The Dolbeault operator induced by a pseudo-flat pair has involutive
antiholomorphic plane as soon as it satisfies the lifting condition. -/
theorem PseudoFlat.bracketClosed (h : PseudoFlat H θ)
    (hd : InducesDbar P H D) (hl : Lifting D) :
    BracketClosed B V (antiPlane P D) :=
  DolbeaultAxes.bracketClosed_of_dbar hd hl h.dbar

theorem PseudoFlat.quotient_bracketClosed (h : PseudoFlat H θ)
    (hl : Lifting (RealConnection.quotientDbar P H)) :
    BracketClosed B V (antiPlane P (RealConnection.quotientDbar P H)) :=
  h.bracketClosed (RealConnection.inducesDbar P H) hl

end NonlinearBKNMorphism.Graphs.Hamiltonian
