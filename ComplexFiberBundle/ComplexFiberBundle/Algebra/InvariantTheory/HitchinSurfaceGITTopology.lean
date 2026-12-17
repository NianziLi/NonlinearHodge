import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceGITComparison
import Mathlib.Analysis.Analytic.Polynomial

/-! # The complex topology of the determinant-one Betti comparison -/

noncomputable section

open Set Topology

namespace NonlinearHodge.PaperGeometry

/-- Complex algebra points carry the topology of pointwise evaluation. -/
scoped instance complexAlgebraPointTopology (A : Type*) [CommRing A] [Algebra ℂ A] :
    TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun φ : A →ₐ[ℂ] ℂ => (φ : A → ℂ)) inferInstance

theorem isInducing_complexAlgebraPointCoe (A : Type*) [CommRing A] [Algebra ℂ A] :
    IsInducing (fun φ : A →ₐ[ℂ] ℂ => (φ : A → ℂ)) := ⟨rfl⟩

theorem continuous_complexAlgebraPointEval {A : Type*} [CommRing A] [Algebra ℂ A] (a : A) :
    Continuous (fun φ : A →ₐ[ℂ] ℂ => φ a) :=
  (continuous_apply a).comp (isInducing_complexAlgebraPointCoe A).continuous

/-- A polynomial presentation induces a closed embedding on complex points,
with the usual topology on the complex coordinate space. -/
theorem isClosedEmbedding_complexAlgebraPointCoordinates
    {A V : Type*} [CommRing A] [Algebra ℂ A] [Fintype V]
    (coordinates : V → A) (generates : Function.Surjective (MvPolynomial.aeval (R := ℂ) coordinates)) :
    IsClosedEmbedding (fun (φ : A →ₐ[ℂ] ℂ) (v : V) => φ (coordinates v)) := by
  let values (φ : A →ₐ[ℂ] ℂ) (v : V) := φ (coordinates v)
  let e := MvPolynomial.aeval (R := ℂ) coordinates
  have heval (p : MvPolynomial V ℂ) (φ : A →ₐ[ℂ] ℂ) :
      MvPolynomial.aeval (values φ) p = φ (e p) :=
    (MvPolynomial.comp_aeval_apply coordinates φ p).symm
  have continuousPoly (p : MvPolynomial V ℂ) :
      Continuous (fun v : V → ℂ => MvPolynomial.aeval v p) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (AnalyticAt.aeval_mvPolynomial
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) i).analyticAt v) p).continuousAt
  let ker : Ideal (MvPolynomial V ℂ) := RingHom.ker e.toRingHom
  let Z : Set (V → ℂ) := ⋂ p : ker, {v | MvPolynomial.aeval v p.val = 0}
  have closedZ : IsClosed Z := isClosed_iInter fun p => isClosed_eq (continuousPoly p.val) continuous_const
  have range_eq : range values = Z := by
    ext v
    constructor
    · rintro ⟨φ,rfl⟩
      apply mem_iInter.mpr
      intro p
      change MvPolynomial.aeval (values φ) p.val = 0
      rw [heval]
      exact (congrArg (fun a => φ a) p.property).trans (map_zero φ)
    · intro hv
      let candidate : {f : MvPolynomial V ℂ →+* ℂ //
          RingHom.ker e.toRingHom ≤ RingHom.ker f} :=
        ⟨(MvPolynomial.aeval v).toRingHom,fun p hp => mem_iInter.mp hv ⟨p,hp⟩⟩
      let f := e.toRingHom.liftOfSurjective generates candidate
      have factors (p : MvPolynomial V ℂ) : f (e p) = MvPolynomial.aeval v p :=
        e.toRingHom.liftOfRightInverse_comp_apply (Function.surjInv generates)
          (Function.rightInverse_surjInv generates) candidate p
      let φ : A →ₐ[ℂ] ℂ :=
        { __ := f
          commutes' := fun c => by simpa only [e,MvPolynomial.aeval_C] using! factors (MvPolynomial.C c) }
      exact ⟨φ,funext fun i => by simpa only [e,MvPolynomial.aeval_X] using! factors (MvPolynomial.X i)⟩
  let lift (v : V → ℂ) (a : A) := MvPolynomial.aeval v (Function.surjInv generates a)
  have comp : lift ∘ values = fun φ : A →ₐ[ℂ] ℂ => (φ : A → ℂ) := by
    funext φ a
    change MvPolynomial.aeval (values φ) _ = φ a
    rw [heval,Function.rightInverse_surjInv generates a]
  have liftContinuous : Continuous lift := continuous_pi fun a => continuousPoly (Function.surjInv generates a)
  have valuesContinuous : Continuous values :=
    continuous_pi fun v => continuous_complexAlgebraPointEval (coordinates v)
  have inducing : IsInducing (lift ∘ values) := by
    rw [comp]
    exact isInducing_complexAlgebraPointCoe A
  have injective : Function.Injective values := by
    intro φ ψ h
    apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := generates a
    exact (heval p φ).symm.trans ((congrArg (fun v => MvPolynomial.aeval v p) h).trans (heval p ψ))
  exact ⟨⟨inducing.of_comp valuesContinuous liftContinuous,injective⟩,range_eq ▸ closedZ⟩

namespace RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype K] [DecidableEq K] [Nonempty K] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H
local notation "Values" => LocalizedTraceVariable K Gen → ℂ

/-- The standard complex topology of the localized invariant spectrum is
induced by the finite word-frame values, whose image is polynomially closed. -/
theorem isClosedEmbedding_surfaceInvariantPointValues
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) :
    let d := surfaceInvariantFrameDenominator ι g traceGeneration restriction frame
    IsClosedEmbedding (fun φ : principalOpenFunctionAlgebra d →ₐ[ℂ] ℂ =>
      surfaceTraceAlgebraPointValues b frame
        (φ.comp (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom)) := by
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  let coordinates := surfaceTraceTableGenerator b frame
  have onto : Function.Surjective (MvPolynomial.aeval (R := ℂ) coordinates) :=
    aeval_functionAlgebraCoordinates_surjective _ coordinates
      (surfaceTracePrincipalOpen_eq_adjoin_traceTable b frame).symm
  apply isClosedEmbedding_complexAlgebraPointCoordinates (e ∘ coordinates)
  intro a
  obtain ⟨p,hp⟩ := onto (e.symm a)
  refine ⟨p,?_⟩
  change (MvPolynomial.aeval (fun i => e (coordinates i))) p = a
  exact (MvPolynomial.comp_aeval_apply coordinates e.toAlgHom p).symm.trans
    ((congrArg e hp).trans (e.apply_symm_apply a))

theorem surfaceInvariantOrbitPointValues
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
    surfaceTraceAlgebraPointValues b frame
      ((surfaceInvariantOrbitPoint traceGeneration restriction frame q).comp
        (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom) =
      localizedTraceVariableValue (representedSurface_traceTable frame q.val) := by
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  funext v
  change surfaceTracePrincipalPoint q (e.symm (e (surfaceTraceTableGenerator b frame v))) =
    (surfaceTraceTableGenerator b frame v).val q
  rw [e.symm_apply_apply]
  rfl

omit [Nonempty ι] [Nonempty K] in
theorem continuous_surfaceTracePrincipalPoint_apply (frame : K → FreeMonoid Gen)
    (a : principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame)) :
    Continuous (fun q => surfaceTracePrincipalPoint q a) := by
  obtain ⟨n,num,fraction⟩ := a.property
  have numContinuous := (continuous_surfaceTraceAlgebraPoint_apply num).comp
    (continuous_subtype_val : Continuous (Subtype.val :
      FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame) → _))
  have denomContinuous := (continuous_surfaceTraceAlgebraPoint_apply
    (surfaceTraceFrameDenominator (ι := ι) frame)).comp
      (continuous_subtype_val : Continuous (Subtype.val :
        FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame) → _))
  have eq : (fun q => surfaceTracePrincipalPoint q a) = fun q =>
      num.val q.val / (surfaceTraceFrameDenominator frame).val q.val ^ n := by
    funext q
    exact (eq_div_iff (pow_ne_zero n q.property)).mpr (fraction q)
  rw [eq]
  exact numContinuous.div (denomContinuous.pow n) (fun q => pow_ne_zero n q.property)

/-- Evaluation of the localized invariant algebra embeds the word-frame
principal open of conjugacy orbits into the complex GIT spectrum. -/
theorem isEmbedding_surfaceInvariantOrbitPoint
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) :
    IsEmbedding (surfaceInvariantOrbitPoint traceGeneration restriction frame) := by
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  let f := surfaceInvariantOrbitPoint traceGeneration restriction frame
  have continuousF : Continuous f := (isInducing_complexAlgebraPointCoe _).continuous_iff.mpr
    (continuous_pi fun a => continuous_surfaceTracePrincipalPoint_apply frame (e.symm a))
  let r (φ : _ →ₐ[ℂ] ℂ) (a : surfaceTraceAlgebra ι g) :=
    φ (e (principalOpenFunctionRestriction _ a))
  let h (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
      irreducibleRepresentedSurfaceOrbits (ι := ι) g :=
    ⟨q.val,irreducible_of_surfaceTracePrincipalOpen b frame q⟩
  have embeddingH : IsEmbedding h :=
    IsEmbedding.subtypeVal.codRestrict _ (fun q => (h q).property)
  have comp : r ∘ f = (fun q : irreducibleRepresentedSurfaceOrbits (ι := ι) g =>
      fun a => surfaceTraceAlgebraPoint q.val a) ∘ h := by
    funext q a
    change surfaceTracePrincipalPoint q (e.symm (e (principalOpenFunctionRestriction _ a))) =
      surfaceTraceAlgebraPoint q.val a
    rw [e.symm_apply_apply]
    rfl
  have inducing : IsInducing (r ∘ f) := by
    rw [comp]
    exact (isEmbedding_surfaceTraceAlgebraEvaluation.comp embeddingH).isInducing
  have continuousR : Continuous r := continuous_pi fun a => continuous_complexAlgebraPointEval _
  exact ⟨inducing.of_comp continuousF continuousR,
    surfaceInvariantOrbitPoint_injective traceGeneration restriction b frame⟩

set_option maxHeartbeats 2800000 in
/-- Near the character of a word-basis representation, evaluation identifies
open neighborhoods in the orbit quotient and in the complex GIT spectrum. -/
theorem exists_local_surfaceInvariantOrbitHomeomorph
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (base : Rep) (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (words : ∀ k, b k = matrixWordValue (representedSurface_matrices base) (frame k)) :
    let v0 := localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices base))
    let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
    let point := surfaceInvariantOrbitPoint traceGeneration restriction frame
    let values :=
      fun φ => surfaceTraceAlgebraPointValues b frame (φ.comp e.toAlgHom)
    ∃ W : Set Values, IsOpen W ∧ v0 ∈ W ∧ IsOpen (values ⁻¹' W) ∧
      IsOpen ((values ∘ point) ⁻¹' W) ∧
      ∃ homeo : ((values ∘ point) ⁻¹' W) ≃ₜ (values ⁻¹' W),
        ∀ q, (homeo q).val = point q.val := by
  intro v0 e point values
  obtain ⟨W,isOpenW,baseIn,unique⟩ :=
    exists_local_unique_surfaceInvariantOrbitPoint traceGeneration restriction base b frame words
  have pointEmbedding := isEmbedding_surfaceInvariantOrbitPoint traceGeneration restriction b frame
  have continuousValues : Continuous values :=
    (isClosedEmbedding_surfaceInvariantPointValues traceGeneration restriction b frame).continuous
  let restrict (q : (values ∘ point) ⁻¹' W) : values ⁻¹' W := ⟨point q.val,q.property⟩
  have restrictEmbedding : IsEmbedding restrict :=
    (pointEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ (fun q => q.property)
  have onto : Function.Surjective restrict := by
    intro φ
    obtain ⟨q,hq,_⟩ := unique φ.val φ.property
    change point q = φ.val at hq
    have inW : values (point q) ∈ W := hq ▸ φ.property
    exact ⟨⟨q,inW⟩,Subtype.ext hq⟩
  let eqv := Equiv.ofBijective restrict ⟨restrictEmbedding.injective,onto⟩
  refine ⟨W,isOpenW,baseIn,isOpenW.preimage continuousValues,
    isOpenW.preimage (continuousValues.comp pointEmbedding.continuous),?_⟩
  exact ⟨{ toEquiv := eqv
           continuous_toFun := restrictEmbedding.continuous
           continuous_invFun := restrictEmbedding.isInducing.continuous_iff.mpr (by
             change Continuous (eqv ∘ eqv.symm)
             rw [Equiv.self_comp_symm]
             exact continuous_id) },fun _ => rfl⟩

end RelativeHolonomy

end NonlinearHodge.PaperGeometry