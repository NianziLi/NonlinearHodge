import ComplexFiberBundle.Geometry.HodgeVariation.VerticalCoordinates
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B G E Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (D : HilbertDeformation (𝕜 := ℂ) G E Y) (C : B →L[ℂ] Y)

/-- Bounded equation and vertical complex action. No choice of a slice
or local extension of a family is part of these data. -/
structure VerticalEquation (R : B × E → Y) (A : G × (B × E) → E) : Prop where
  zero : R 0 = 0
  eqsmooth : ContDiffAt ℂ 1 R 0
  eqderiv : HasFDerivAt R (C.coprod D.residual) 0
  identity : ∀ᶠ p in 𝓝 (0 : B × E), A (0,p) = p.2
  invariant : ∀ᶠ p in 𝓝 (0 : G × (B × E)), R (vertical A p) = 0 ↔ R p.2 = 0
  action : ContDiffAt ℂ 1 A 0
  derivative : HasFDerivAt A (D.gauge.coprod (ContinuousLinearMap.snd ℂ B E)) 0

def tangent : (B × D.Harmonic) →L[ℂ] B × E :=
  (preSlice D C).comp (ContinuousLinearMap.inl ℂ (B × D.Harmonic) D.Normal)

variable {R : B × E → Y} {A : G × (B × E) → E}

theorem relative_product (h : VerticalEquation D C R A) :
    ∃ P : SolutionProduct 1 (vertical A) (fun z => R z = 0) 0 (tangent D C),
      ∀ p, (P.sectionMap p).1 = p.1 := by
  let S := preSlice D C
  have hS : S 0 = 0 := map_zero _
  have hr : ContDiffAt ℂ 1 (R ∘ S) 0 :=
    (show ContDiffAt ℂ 1 R (S 0) by rw [hS]; exact h.eqsmooth).comp _ S.contDiff.contDiffAt
  have dr : HasFDerivAt (R ∘ S)
      (D.normalResidual.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℂ (B × D.Harmonic) D.Normal)) 0 := by
    have h' : HasFDerivAt R (C.coprod D.residual) (S 0) := by rw [hS]; exact h.eqderiv
    exact (h'.comp _ S.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext (normal_derivative D C))
  have h0 : (R ∘ S) (0,0) = 0 := by
    change R (S 0) = 0
    rw [hS,h.zero]
  obtain ⟨φ,hφ,cφ,dφ,eφ,gφ⟩ := exists_implicit_graph (n := 1) le_rfl
    (R ∘ S) D.normalResidual h0 hr dr
  let U := (ContinuousLinearMap.id ℂ G).prodMap S
  have hu : U 0 = 0 := map_zero _
  have ca : ContDiffAt ℂ 1 (vertical A) 0 :=
    contDiffAt_snd.fst.prodMk h.action
  have da : HasFDerivAt (vertical A) (verticalDerivative (B := B) D) 0 :=
    hasFDerivAt_snd.fst.prodMk h.derivative
  have hca : ContDiffAt ℂ 1 (vertical A ∘ U) 0 :=
    (show ContDiffAt ℂ 1 (vertical A) (U 0) by rw [hu]; exact ca).comp _ U.contDiff.contDiffAt
  have hda : HasFDerivAt (vertical A ∘ U) (splitting D C).toContinuousLinearMap 0 := by
    have hd : HasFDerivAt (vertical A) (verticalDerivative (B := B) D) (U 0) :=
      by rw [hu]; exact da
    exact (hd.comp _ U.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext (verticalDerivative_apply D C))
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa only [hu] using (U.continuous.continuousAt (x := 0)).tendsto
  have hs : Tendsto S (𝓝 0) (𝓝 0) := by
    simpa only [hS] using (S.continuous.continuousAt (x := 0)).tendsto
  have inv := ht.eventually h.invariant
  have hi : ∀ᶠ p in 𝓝 0, vertical A (0,S p) = S p :=
    (hs.eventually h.identity).mono fun _ hx => Prod.ext rfl hx
  have hprod := exists_solution_product_of_graph (n := 1) le_rfl
    (vertical A) S (fun z => R z = 0) (R ∘ S) φ hφ cφ dφ eφ gφ
    (splitting D C) hca hda inv hi
  have hx : S (0,0) = 0 := hS
  rw [hx] at hprod
  obtain ⟨P,hP⟩ := hprod
  exact ⟨P,fun p => by rw [hP]; rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
