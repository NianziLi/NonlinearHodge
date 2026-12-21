import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar

/-!
# Holomorphic evaluation of the principal bundle in coordinates

A principal horizontal vector and its complex rotation are tangent to the
reduction. Evaluate their images using the induced connection on the quotient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


open Coupling.Global
open private firstAxis secondAxis underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

def reducedLocus (p : P.carrier) : Set P.model :=
  (chartAt T p).symm ⁻¹' Set.range i.inc

theorem through_inclusion (r : R) (w : W) :
    Through (reducedLocus i (i.inc r)) (chartAt T (i.inc r) (i.inc r)) (i.di r w) := by
  let a := chartAt W r
  let c := chartAt T (i.inc r)
  let f := c ∘ i.inc ∘ a.symm
  have hr : r ∈ a.source := mem_chart_source _ _
  have hp : i.inc r ∈ c.source := mem_chart_source _ _
  have hi := (i.smooth r).mdifferentiableAt (by simp)
  have hf : DifferentiableAt ℝ f (a r) := by
    have h := ((mdifferentiableAt_iff i.inc r).mp hi).2
    rw [modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at h
    exact h
  have hm : ∀ᶠ z in 𝓝 (a r), f z ∈ reducedLocus i (i.inc r) := by
    have hn : ∀ᶠ z in 𝓝 (a r), i.inc (a.symm z) ∈ c.source :=
      (a.symm.continuousAt (a.map_source hr)).eventually (by
        rw [a.left_inv hr]
        exact hi.continuousAt.eventually (c.open_source.eventually_mem hp))
    filter_upwards [hn] with z hz
    exact ⟨a.symm z,(c.left_inv hz).symm⟩
  have hd : i.di r = fderiv ℝ f (a r) := by
    unfold WeakReduction.di tangentD mfderiv
    rw [ite_eq_left hi,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    rfl
  have ht := Through.of_tangent hf hm w
  rwa [hd,← show f (a r) = chartAt T (i.inc r) (i.inc r) by simp [f,a,c]]

theorem through_pair (L : PrincipalConnection π)
    (L' : PrincipalConnection i.bundle)
    (h : ∀ r b, L.horizontal (i.inc r) b = i.di r (L'.horizontal r b)) (r : R) (b : S.model) :
    Through (reducedLocus i (i.inc r)) (chartAt T (i.inc r) (i.inc r))
      (L.horizontal (i.inc r) b) ∧
    Through (reducedLocus i (i.inc r)) (chartAt T (i.inc r) (i.inc r))
      (Complex.I • L.horizontal (i.inc r) b) := by
  rw [← map_smul,h,h]
  exact ⟨through_inclusion i _ _,through_inclusion i _ _⟩

/-- Evaluate a principal frame on the fiber in local coordinates. -/
def plot (p : P.carrier) (y : Y) (z : P.model × E) : X :=
  Q.q ((chartAt T p).symm z.1,(chartAt E y).symm z.2)

theorem plot_center (p : P.carrier) (y : Y) :
    plot Q p y (chartAt T p p,chartAt E y y) = Q.q (p,y) := by
  simp only [plot,OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _)]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]

theorem plot_smooth (p : P.carrier) (y : Y) :
    ContMDiffAt 𝓘(ℂ,T × E) 𝓘(ℂ,A) ∞ (plot Q p y) (chartAt T p p,chartAt E y y) := by
  let _ : ChartedSpace (T × E) (P.carrier × Y) := prodChartedSpace T P.carrier E Y
  let _ : IsManifold 𝓘(ℂ,T × E) 1 (P.carrier × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod P.carrier Y
  have h := Q.holQ
  rw [← modelWithCornersSelf_prod] at h
  let _ := complexAtlasSmooth (T × E) (P.carrier × Y)
  let a := chartAt (T × E) (p,y)
  have ht : (p,y) ∈ a.source := mem_chart_source _ _
  have hv : ContMDiffAt 𝓘(ℂ,T × E) 𝓘(ℂ,T × E) ∞ a.symm (a (p,y)) :=
    contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds (a.map_source ht))
  exact ((holomorphic_smooth h) _).comp _ hv

private theorem plot_D (p : P.carrier) (y : Y) (a : P.model × E) :
    D (T × E) A (plot Q p y) (chartAt T p p,chartAt E y y) a =
      productD ℝ T E A Q.q p y a := by
  have h := (smoothAt_of_complex (plot_smooth Q p y)).mdifferentiableAt (by simp)
  have h' := (Q.smoothQ (p,y)).mdifferentiableAt (by simp)
  unfold D productD mfderiv
  rw [ite_eq_left h,ite_eq_left h']
  simp only [modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  rw [show Set.range ((𝓘(ℝ,T)).prod (𝓘(ℝ,E))) = univ from Set.range_id, fderivWithin_univ]
  change fderiv ℝ ((chartAt A (plot Q p y (chartAt T p p,chartAt E y y))) ∘
    plot Q p y) (chartAt T p p,chartAt E y y) a = _
  rw [plot_center]
  rfl

theorem plot_horizontal (L : PrincipalConnection π) (p : P.carrier) (y : Y) (b : S.model) :
    D (T × E) A (plot Q p y) (chartAt T p p,chartAt E y y) (L.horizontal p b,0) =
      (associatedFamily Q L (Q.q (p,y))).val b := by
  rw [plot_D,associated_on]
  exact ((firstAxis ((Q.smoothQ (p,y)).mdifferentiableAt (by simp))).2 _).trans
    (underlyingDerivative (firstAxis (Q.holQ (p,y))).1 _)

theorem plot_vertical (p : P.carrier) (y : Y) (v : E) :
    D (T × E) A (plot Q p y) (chartAt T p p,chartAt E y y) (0,v) =
      D E A (fun t => Q.q (p,t)) y v := by
  rw [plot_D]
  exact (secondAxis ((Q.smoothQ (p,y)).mdifferentiableAt (by simp))).2 _

end NonlinearBKNMorphism.Polarized.Principal
