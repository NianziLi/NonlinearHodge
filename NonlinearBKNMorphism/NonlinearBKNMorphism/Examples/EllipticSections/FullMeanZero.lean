import NonlinearBKNMorphism.Examples.EllipticSections.FiberHamiltonians
import NonlinearBKNMorphism.Examples.EllipticSections.UnifiedSuspensions

/-!
# The full comoment and the equations of Example 4.20

On the actual suspension, the normalized potential satisfies all three
infinitesimal identities for a fiber comoment on its entire Hamiltonian
domain. The resulting harmonic structure has the descended area form
as its coupling.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.FullMeanZero

open Subexamples.Conic.Elliptic TranslationFrame Filter Set Topology VectorField MeasureTheory
open Graphs Graphs.Suspension Coupling Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Examples.EllipticSections.Hamiltonian
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "E" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
local notation "R" => 𝓘(ℝ,ℂ)
local notation "T" => 𝓘(ℝ,ℂ × ℂ)

variable (L M : PeriodPair) (a : Base M)

attribute [local instance] realBase realElliptic

local notation "X" => Space L M a
local notation "f" => project L M a
local notation "Q" => quotient L M a
local notation "d" => ellipticFrame L M a

open Coupling.LocalField Graphs.Hamiltonian.GeometricData

theorem law : (full L M a).HamiltonianLaw (Frame.area d) := by
  intro r Z hZ x hx
  obtain ⟨⟨t,z⟩,rfl⟩ := (spaceCover L M a).surjective x
  have ht : projection L t ∈ (chartAt ℂ r).source := by
    rw [← fiber_quotient,project_fiber] at hx
    exact hx
  obtain ⟨U,hu,h⟩ := family hZ ht
  refine ⟨Matches.smooth h hu z,?_⟩
  intro v hv
  have he : v = (0,v.2) := Prod.ext (((ellipticFrame L M a).projectionD _ v).symm.trans hv) rfl
  have hh := Matches.deriv h hu z (0,v.2)
  have hd : ContDiff ℝ ∞ (lifted (fun s => comoment M (U s))) := smooth_family hu
  rw [← v_deriv hd] at hh
  have hz := h.self_of_nhds (projection M z)
  rw [fiber_quotient] at hz
  change mfderiv T 𝓘(ℝ,ℝ) ((full L M a).value Z) (Q (t,z)) v =
    -Square.totalForm ![Z (Q (t,z)),v]
  rw [hz,he,Square.total_eval]
  exact hh.trans ((moment_potential (U t)).equation _ _)

theorem relative : RelativeLaw (P := Frame.bundle d) (Frame.metric d) (full L M a) :=
  (relativeLaw_iff (Frame.induces d)).mpr (law L M a)

theorem base_axis (r x : Base L) (b : ℂ) : baseAxis r b x = b := by
  let p := chartAt ℂ r x
  change mfderiv R R (atlasChart L _).symm p b = b
  rw [atlasChart_symm]
  let h := atlas_projection L p
  have hs := smooth_at («f» := projection L) (x := p)
    (Eventually.of_forall fun z => (atlas_projection L z).mdifferentiableAt)
  have e := real_derivative h.mdifferentiableAt (hs.mdifferentiableAt (by simp)) b
  rw [h.mfderiv] at e
  exact e

theorem lift_axis (r : Base L) (b : ℂ) :
    lift L M a (horizontalAxis (Frame.connection d) r b) = Hamiltonian.horizontalLift (fun _ => b) := by
  funext p
  change (baseAxis r b (f (Q p)),(0:ℂ)) = (b,0)
  rw [base_axis]

theorem parallel : (full L M a).Parallel (Frame.connection d) := by
  intro r b Z hZ x hx
  obtain ⟨⟨t,z⟩,rfl⟩ := (spaceCover L M a).surjective x
  have ht : projection L t ∈ (chartAt ℂ r).source := by
    rw [← fiber_quotient,project_fiber] at hx
    exact hx
  obtain ⟨U,hu,h⟩ := family hZ ht
  obtain ⟨V,hv⟩ := parallel_formula hu (fun _ => b) t (differentiableAt_const _)
  let A := horizontalAxis (Frame.connection d) r b
  let W := mlieBracket T A Z
  have hw (y : Base M) : W (fiber L M a t y) = (0,V.val y) := by
    obtain ⟨w,rfl⟩ := (covering M).surjective y
    have hx' : f (Q (t,w)) ∈ (chartAt ℂ r).source := by
      rw [← fiber_quotient,project_fiber]
      exact ht
    have ha : Regular A (Q (t,w)) :=
      horizontal_smooth (P := Frame.bundle d) (K := Frame.connection d) hx' b
    rw [fiber_quotient]
    refine (lift_bracket ha (hZ _ hx').1).trans ?_
    rw [show lift L M a A = _ from lift_axis L M a r b]
    exact ((EventuallyEq.rfl).lieBracket_vectorField_eq (Matches.lift_eq h w)).trans (hv w).1
  refine ⟨?_,?_⟩
  · rw [← fiber_quotient,project_fiber]
    exact member hw
  · have ea : A (Q (t,z)) = (b,(0:ℂ)) := congrFun (lift_axis L M a r b) (t,z)
    change mfderiv T 𝓘(ℝ,ℝ) ((full L M a).value Z) (Q (t,z)) (A (Q (t,z))) =
      (full L M a).value W (Q (t,z))
    rw [ea,Matches.deriv h hu,(hv z).2,← fiber_quotient,eval_fiber hw]

variable {L M a}

theorem vertical_D {U : ℂ → fields M} (hu : SmoothFamily U) (t z w : ℂ) :
    fderiv ℝ (verticalLift U) (t,z) (0,w) =
      (0,Hamiltonian.D M (U t).val (projection M z) w) := by
  have hd : ContDiff ℝ ∞ (lifted (fun s => (U s).val)) := hu
  have hv := (hasFDerivAt_const (0:ℂ) (t,z)).prodMk
    (hd.differentiable (by simp) (t,z)).hasFDerivAt
  have e : fderiv ℝ (verticalLift U) (t,z) =
      (0 : E →L[ℝ] ℂ).prod (fderiv ℝ (lifted (fun s => (U s).val)) (t,z)) := hv.fderiv
  rw [e,v_deriv hd]
  rfl

theorem vertical_bracket {U V : ℂ → fields M} (hu : SmoothFamily U) (hv : SmoothFamily V)
    (t z : ℂ) : lieBracket ℝ (verticalLift U) (verticalLift V) (t,z) =
      (0,(Hamiltonian.lie (U t) (V t)).val (projection M z)) := by
  change fderiv ℝ (verticalLift V) (t,z) (0,(U t).val (projection M z)) -
      fderiv ℝ (verticalLift U) (t,z) (0,(V t).val (projection M z)) = _
  rw [vertical_D hv,vertical_D hu,Prod.mk_sub_mk,sub_zero]
  rfl

variable (L M a)

theorem equivariant : Equivariant (P := Frame.bundle d) (Frame.metric d) (full L M a) := by
  intro r Z hZ W hW x hx
  obtain ⟨⟨t,z⟩,rfl⟩ := (spaceCover L M a).surjective x
  have ht : projection L t ∈ (chartAt ℂ r).source := by
    change f (Q (t,z)) ∈ _ at hx
    rw [← fiber_quotient,project_fiber] at hx
    exact hx
  obtain ⟨U,hu,h⟩ := family hZ ht
  obtain ⟨V,hv,k⟩ := family hW ht
  let B := mlieBracket T Z W
  have hb (y : Base M) : B (fiber L M a t y) =
      (0,(Hamiltonian.lie (U t) (V t)).val y) := by
    obtain ⟨w,rfl⟩ := (covering M).surjective y
    have hx' : f (Q (t,w)) ∈ (chartAt ℂ r).source := by
      rw [← fiber_quotient,project_fiber]
      exact ht
    rw [fiber_quotient]
    refine (lift_bracket (hZ (Q (t,w)) hx').1 (hW (Q (t,w)) hx').1).trans ?_
    exact ((Matches.lift_eq h w).lieBracket_vectorField_eq (Matches.lift_eq k w)).trans
      (vertical_bracket hu hv t w)
  have hm : FiberComoment.along f B (f (Q (t,z))) ∈ (full L M a).space (f (Q (t,z))) := by
    rw [← fiber_quotient,project_fiber]
    exact member hb
  refine ⟨hm,?_⟩
  refine (FiberComoment.value_eq (full L M a) B hm).symm.trans ?_
  change (full L M a).value B (Q (t,z)) = Square.totalForm ![Z (Q (t,z)),W (Q (t,z))]
  rw [← fiber_quotient,eval_fiber hb,Hamiltonian.equivariant,h.self_of_nhds,k.self_of_nhds,
    Square.total_eval]

open Bochner

def axes (x : X) : HolomorphicAxes (P := Frame.bundle d) (Frame.connection d)
    (FlatHarmonic.zeroHiggs (Frame.bundle d)) 0 (full L M a) x
    (Frame.domainAt d (f x)) (Base M) where
  coordinates := Frame.coordinates d x
  horizontal := (FlatHarmonic.axes (Frame.coordinates d x) (Frame.constant d x)).horizontal
  vertical := (FlatHarmonic.axes (Frame.coordinates d x) (Frame.constant d x)).vertical
  adapted := by
    intro b y hy
    refine ⟨((FlatHarmonic.axes (Frame.coordinates d x) (Frame.constant d x)).adapted b y hy).1,?_⟩
    rw [FlatHarmonic.generator_zero]
    exact ((full L M a).space (f y)).zero_mem

def harmonic : HarmonicCharts (Frame.metric d) (Frame.connection d)
    (FlatHarmonic.zeroHiggs (Frame.bundle d)) 0 (fun x => Frame.domainAt d (f x)) (fun _ => Base M) :=
  .of_operators (axes L M a) (parallel L M a) (equivariant L M a) (relative L M a)
    (Frame.preserves d) (by
      intro x
      exact (FlatHarmonic.axes (Frame.coordinates d x) (Frame.constant d x)).harmonic_iff.mp
        ((Frame.harmonic d).tensors x))

def unified : UnifiedCharts.{0,0,0,0,0} (Frame.metric d) (Frame.connection d)
    (FlatHarmonic.zeroHiggs (Frame.bundle d)) 0 ℂ := .positive (harmonic L M a)

theorem unified_normalized {r : Base L} {Z : Field L M a} {t : ℂ}
    (h : (unified L M a).moment.Admissible Z r)
    (ht : projection L t ∈ (chartAt ℂ r).source) :
    ∫ y, (unified L M a).moment.value Z (fiber L M a t y) ∂flatVolume M = 0 :=
  normalized (L := L) (M := M) (a := a) h ht

theorem potential_zero (x : X) (b c : ℂ) :
    realPotential (unified L M a).presentation x ![b,c] = 0 := by
  let r := f x
  let A := curvatureAxis (Frame.connection d) r b c
  have h := (unified L M a).action.represents r b c x (mem_chart_source _ _)
  have he := h.2
  rw [coefficients,Global.eval_comp] at he
  have hb : Global.D ℂ ℂ (chartAt ℂ r).symm (chartAt ℂ r ((Frame.bundle d).f x)) b = b :=
    base_axis L r (f x) b
  have hc : Global.D ℂ ℂ (chartAt ℂ r).symm (chartAt ℂ r ((Frame.bundle d).f x)) c = c :=
    base_axis L r (f x) c
  rw [hb,hc] at he
  refine he.trans ?_
  let m := (unified L M a).moment
  have hm : FiberComoment.along f A (f x) ∈ m.space (f x) := h.1
  have ha : (⟨_,hm⟩ : m.space (f x)) = 0 := by
    apply Subtype.ext
    funext y
    exact Frame.flat d r y.val (by
      rw [y.property]
      exact mem_chart_source _ _) b c
  exact (FiberComoment.value_eq m A hm).trans ((congrArg (m.μ x) ha).trans (map_zero _))

private theorem coupling_congr (q q' : UnifiedCharts.{0,0,0,0,0} (Frame.metric d)
    (Frame.connection d) (FlatHarmonic.zeroHiggs (Frame.bundle d)) 0 ℂ)
    (h : ∀ x b c, realPotential q.presentation x ![b,c] =
      realPotential q'.presentation x ![b,c]) : q.coupling = q'.coupling := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  refine (auxiliary_eval q.presentation x (v 0) (v 1)).trans ?_
  refine Eq.trans ?_ (auxiliary_eval q'.presentation x (v 0) (v 1)).symm
  exact congrArg (fun z => Bochner.connectionForm (Frame.metric d) (Frame.connection d) x
    (v 0) (v 1) - z) (h x _ _)

theorem coupling : (unified L M a).coupling = Frame.area d :=
  (coupling_congr L M a (unified L M a) (Frame.unified d) (fun x b c =>
    (potential_zero L M a x b c).trans (Frame.potential_zero d x b c).symm)).trans
      (Frame.coupling_eq d)


end NonlinearBKNMorphism.Examples.EllipticSections.FullMeanZero
