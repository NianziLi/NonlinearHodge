import ComplexFiberBundle.Geometry.AtiyahClass.CurvatureObstruction
import ComplexFiberBundle.Geometry.AtiyahClass.FullDolbeaultComparison
import ComplexFiberBundle.Geometry.Suspension.CurveCurvatureSuspension
import ComplexFiberBundle.Geometry.FlatBundles.DifferentialRiemannHilbert
import ComplexFiberBundle.Geometry.FlatBundles.UniversalCoverFromPaths

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Corollary 3.22.
The step between Theorems 3.5 and 3.21 is to obtain a complete flat
splitting on the original total space. We use the global Dolbeault
primitive of the mixed curvature, the curve first-integral theorem,
and properness of the projection with compact fiber. The universal
cover used in the reconstruction is supplied by the path construction.
-/

noncomputable section

open CategoryTheory Filter TopologicalSpace
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open CoverDolbeault AdaptedFrames FlatCharts Suspension
open AdaptedFrames.Calculus

namespace ComplexFiberBundle.Geometry.FlatBundles.CurveMonodromy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Curvature

variable {E B X S : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))

/-- Vanishing of the mixed curvature class in the global Dolbeault
complex of the submersion. The existential binders select a relatively
holomorphic pure connection representing the class of the paper. -/
def MixedClassVanishes : Prop :=
  letI := NormedSpace.restrictScalars ℝ ℂ B
  let k := Submersion.submersionAtlas hf surj
  let hk := Submersion.submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  ∃ (n : C.PureConnection) (r : C.RelativelyHolomorphic n),
    GlobalDolbeault.classOf C.dbar (C.mixedRepresentative n r) =
      GlobalDolbeault.classOf C.dbar 0

/-- The mixed representative of Theorem 3.5 gives a global primitive
for the curvature of the pure connection. The transgression criterion
then produces the holomorphic tangent splitting. -/
private theorem liftOfMixedClass (zero : MixedClassVanishes hf surj) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    Nonempty ((Submersion.submersionAtlas hf surj).HolomorphicLift) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  let k := Submersion.submersionAtlas hf surj
  let hk := Submersion.submersionAtlas_inverseHolomorphic hf surj
  let C := k.exteriorCalculus hk
  unfold MixedClassVanishes at zero
  obtain ⟨n, r, hz⟩ := zero
  have hm : C.curvature n = C.mixedRepresentative n r :=
    ((Submersion.theorem_3_5_fullDolbeault hf surj n).2.2 r).2.1
  have he : ∃ t, C.dbar.d0 ⊤ t = (C.curvature n).val := by
    rw [hm]
    obtain ⟨t, ht⟩ := (GlobalDolbeault.class_eq_iff C.dbar 0
      (C.mixedRepresentative n r)).mp hz.symm
    exact ⟨t, ht.trans (sub_zero _)⟩
  have a := k.chartImageAnalysis C rfl rfl
  obtain ⟨σ, hσ⟩ :=
    (global_curvature_exact_iff_splitting C a.smoothMatrix n).mp he
  exact ⟨⟨σ, hσ⟩⟩

end Curvature

section Representations

variable {G : Type} [Group G]

/-- Regard a homomorphism to the holomorphic automorphism group as
an object of the representation category in Theorem 3.21. -/
def actionOfRepresentation {Y : ComplexManifold.{0}}
    (ρ : G →* CategoryTheory.Aut Y) : ComplexManifold.Representations G :=
  { V := Y
    ρ := (CategoryTheory.Aut.toEnd (X := Y)).comp ρ }

/-- The inverse of the action of a group element is the action of its
inverse. This realizes the categorical action by actual automorphisms. -/
private theorem representationOfAction (R : ComplexManifold.Representations G)
    {Y : ComplexManifold.{0}} (hY : R.V = Y) :
    ∃ ρ : G →* CategoryTheory.Aut Y, actionOfRepresentation ρ = R := by
  subst Y
  let u (g : G) : R.V ≅ R.V :=
    { hom := (R.ρ g).asHom
      inv := (R.ρ (g⁻¹)).asHom
      hom_inv_id := by
        change (R.ρ (g⁻¹) * R.ρ g).asHom = (1 : CategoryTheory.End R.V).asHom
        rw [← map_mul, inv_mul_cancel, map_one]
      inv_hom_id := by
        change (R.ρ g * R.ρ (g⁻¹)).asHom = (1 : CategoryTheory.End R.V).asHom
        rw [← map_mul, mul_inv_cancel, map_one] }
  let ρ : G →* CategoryTheory.Aut R.V :=
    { toFun := fun g => CategoryTheory.Aut.of (u g)
      map_one' := by
        apply (CategoryTheory.Aut.isoEquiv (X := R.V)).injective
        refine CategoryTheory.Iso.ext ?_
        exact congrArg (fun a : CategoryTheory.End R.V => a.asHom) (map_one R.ρ)
      map_mul' := by
        intro g h
        apply (CategoryTheory.Aut.isoEquiv (X := R.V)).injective
        refine CategoryTheory.Iso.ext ?_
        exact congrArg (fun a : CategoryTheory.End R.V => a.asHom) (map_mul R.ρ g h) }
  exact ⟨ρ, rfl⟩

end Representations

section Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
  {X Y : ComplexManifold.{0}} {f : X.carrier → S}
  (hf : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) f)
  (d : ∀ _ : S, Bundle.Trivialization Y.carrier f)
  (covers : ∀ b, b ∈ (d b).baseSet)
  (inverse : ∀ b q, q ∈ (d b).target → MDifferentiableAt
    (𝓘(ℂ,ℂ).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
      (d b).toOpenPartialHomeomorph.symm q)

include hf d covers inverse in
/-- A constant fiber coordinate in a holomorphic bundle chart gives
a local holomorphic section through each point. Its differential is
a right inverse of the differential of the projection. -/
theorem differentialSurjective (x : X.carrier) :
    Function.Surjective (mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) f x) := by
  let t := d (f x)
  let e := t.toOpenPartialHomeomorph
  have hx : x ∈ t.source := by
    rw [t.source_eq]
    exact covers (f x)
  let i : S → S × Y.carrier := fun b => (b, (e x).2)
  have hi : i (f x) = e x := Prod.ext (t.proj_toFun x hx).symm rfl
  have ht : i (f x) ∈ e.target := by
    rw [hi]
    exact e.map_source hx
  have hdi : MDifferentiableAt 𝓘(ℂ,ℂ) (𝓘(ℂ,ℂ).prod 𝓘(ℂ,Y.model)) i (f x) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  let j : S → X.carrier := e.symm ∘ i
  have hj : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,X.model) j (f x) :=
    (inverse (f x) (i (f x)) ht).comp (f x) hdi
  have hjx : j (f x) = x := (congrArg (fun p => e.symm p) hi).trans (e.left_inv hx)
  have hc : f ∘ j =ᶠ[𝓝 (f x)] id := by
    filter_upwards [hdi.continuousAt (e.open_target.mem_nhds ht)] with b hb
    change i b ∈ e.target at hb
    exact (t.proj_toFun (j b) (e.map_target hb)).symm.trans
      (congrArg Prod.fst (e.right_inv hb))
  have hd := mfderiv_comp (f x) (hf (j (f x))) hj
  rw [hc.mfderiv_eq, mfderiv_id] at hd
  have hs : Function.Surjective
      (mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) f (j (f x))) := by
    intro v
    exact ⟨mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,X.model) j (f x) v, DFunLike.congr_fun hd.symm v⟩
  exact Eq.mp (congrArg (fun y : X.carrier =>
    Function.Surjective (mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) f y)) hjx) hs

/-- Li–Sheng, Corollary 3.22. At every base point there is a
representation of the fundamental group on the specified compact
complex fiber whose Riemann–Hilbert reconstruction is isomorphic to
the given bundle equipped with a complete flat holomorphic splitting.
The equality of dependent pairs fixes the total manifold and projection
of that splitting simultaneously. -/
theorem ofVanishingMixedClass [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [CompactSpace Y.carrier]
    (forward : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X.model)
      (𝓘(ℂ,ℂ).prod 𝓘(ℂ,Y.model)) (d b) x)
    (s : S)
    (zero : MixedClassVanishes hf (differentialSurjective hf d covers inverse)) :
    let B := scalarComplexManifold S
    letI : ConnectedSpace B.carrier := inferInstanceAs (ConnectedSpace S)
    let RH := CompleteBundle.theorem_3_21 B (PathCover.universal B.carrier) s
    ∃ (ρ : FundamentalGroup S s →* CategoryTheory.Aut Y) (P : CompleteBundle B),
      (⟨P.total, P.projection.toFun⟩ : Σ T : ComplexManifold.{0}, T.carrier → S) =
        ⟨X, f⟩ ∧
      P.fiber = Y ∧
      Nonempty (RH.inverse.obj (actionOfRepresentation ρ) ≅ P) := by
  let B := scalarComplexManifold S
  letI : ConnectedSpace B.carrier := inferInstanceAs (ConnectedSpace S)
  letI : LocallyPathConnectedSpace B.carrier :=
    ChartedSpace.locallyPathConnectedSpace B.model B.carrier
  letI : CompactlyGeneratedSpace B.carrier := inferInstanceAs (CompactlyGeneratedSpace S)
  let RH := CompleteBundle.theorem_3_21 B (PathCover.universal B.carrier) s
  have surj := differentialSurjective hf d covers inverse
  let k := Submersion.submersionAtlas hf surj
  have hk := Submersion.submersionAtlas_inverseHolomorphic hf surj
  obtain ⟨σ⟩ := liftOfMixedClass hf surj zero
  let Z := PeriodCoordinates.vectorComplexManifold (Submersion.RelativeModel X.model ℂ)
  -- On a complex curve the holomorphic splitting is automatically flat.
  let integrals : ∀ x : X.carrier,
      FirstIntegral (X := X) (B := B) (f := f) σ.val Z x := by
    intro x
    apply Classical.choice
    refine curve_firstIntegral k σ (fun i z => ?_) x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (k.exteriorCalculus hk).inverseHol i z
  -- Compactness of the typical fiber supplies completeness on the original space.
  have proper : IsProperMap f := compactFiber_isProperMap hf.continuous d covers
  let plaques := plaques_of_firstIntegrals (X := X) (B := B) (Z := Z) (f := f)
    σ.val hf integrals
  let P : CompleteBundle B :=
    { total := X
      fiber := Y
      transverse := Z
      projection := ⟨f, hf⟩
      lift := σ.val
      firstIntegral := integrals
      trivialization := d
      covers := covers
      forward := forward
      inverse := inverse
      complete := plaques.val.smoothComplete_of_proper σ.val plaques.property proper }
  -- The product charts identify the monodromy fiber with Y.
  have hY : (RH.functor.obj P).V = Y := rfl
  obtain ⟨ρ, hρ⟩ := representationOfAction (RH.functor.obj P) hY
  exact ⟨ρ, P, rfl, rfl,
    ⟨RH.inverse.mapIso (eqToIso hρ) ≪≫ (RH.unitIso.app P).symm⟩⟩

end Curves
end ComplexFiberBundle.Geometry.FlatBundles.CurveMonodromy
end
