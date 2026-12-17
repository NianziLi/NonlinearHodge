import ComplexFiberBundle.Geometry.HodgeVariation.HiggsPointDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.QuadraticSolutionSlice

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


open Asymptotics
variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

open NonlinearHodge.PaperGeometry.HitchinSlice
open scoped ContDiff
variable {W U F : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {Q : Type*} [Group Q] [TopologicalSpace Q]

/-- Pass from the harmonic kernel in the Hilbert complex to the
cohomology of the smooth infinitesimal deformation complex. -/
def harmonicClass (H : FixedPair P)
    (D : HilbertDeformation (𝕜 := ℂ) W U F)
    (a : D.Harmonic →ₗ[ℂ] cycles (asField H)) : D.Harmonic →ₗ[ℝ] Vertical H :=
  ((gauges (asField H)).mkQ.comp a).restrictScalars ℝ

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    [CompleteSpace W] [CompleteSpace U] [CompleteSpace F] [TopologicalSpace Q] in
lemma section_point_jet (H : FixedPair P)
    (D : HilbertDeformation (𝕜 := ℂ) W U F)
    (a : D.Harmonic →ₗ[ℂ] cycles (asField H)) (i : ι) (z : ℂ)
    (ev : U →L[ℂ] (Fin n → ℂ))
    (ha : ∀ t, ev (D.harmonicInclusion t) = C.B.equivFun ((a t).val.2 i z))
    (solution : U → Prop) [MulAction Q (Subtype solution)]
    (π : MulAction.orbitRel.Quotient Q (Subtype solution) → SolutionClass P)
    (rep : ∀ᶠ y in 𝓝 (0 : U), ∀ hy : solution y,
      ∃ (S : CurveSolution P) (A : L ≃ₗ[ℂ] L),
        Quot.mk _ S = π (orbitMk (G := Q) ⟨y,hy⟩) ∧ (∀ v w, A ⁅v,w⁆ = ⁅A v,A w⁆) ∧
        C.B.equivFun (H.phi i z) + ev y = C.B.equivFun (A (S.phi i z)))
    (σ : D.Harmonic → U) (hs : σ 0 = 0) (hd : HasFDerivAt σ D.harmonicInclusion 0)
    (q : D.Harmonic → MulAction.orbitRel.Quotient Q (Subtype solution))
    (hq : ∀ᶠ t in 𝓝 (0 : D.Harmonic),
      ∃ ht : solution (σ t), q t = orbitMk (G := Q) ⟨σ t,ht⟩) :
    PointJet H i z (π ∘ q) (harmonicClass H D a) := by
  let f (t : D.Harmonic) := C.B.equivFun.symm (C.B.equivFun (H.phi i z) + ev (σ t))
  refine ⟨f,(ev.comp D.harmonicInclusion).restrictScalars ℝ,?_,?_,?_,?_⟩
  · simp [f,hs]
  · simp only [f,LinearEquiv.apply_symm_apply]
    exact ((ev.hasFDerivAt.comp 0 hd).const_add (C.B.equivFun (H.phi i z))).restrictScalars ℝ
  · have ht : Tendsto σ (𝓝 0) (𝓝 0) := by
      simpa only [hs] using hd.continuousAt.tendsto
    filter_upwards [hq,ht.eventually rep] with t he h
    obtain ⟨hp,hy⟩ := he
    obtain ⟨S,A,hS,hA,heq⟩ := h hp
    refine ⟨S,A,?_,hA,?_⟩
    · rw [Function.comp_apply,hy]
      exact hS
    · simp only [f,heq,LinearEquiv.symm_apply_apply]
  · intro t
    refine ⟨a t,0,rfl,?_⟩
    change ev (D.harmonicInclusion t) = _
    rw [ha,lie_zero,add_zero]

/-- A regular polynomial equation with an effective proper gauge action
admits quotient coordinates in which the Hamiltonian differential can
be computed from the linear harmonic representatives. The orbit chart,
slice and parameter derivatives are conclusions. -/
theorem hamiltonian_polynomial_orbit (H : FixedPair P)
    (i : ι) (x : ℂ) (r : ℝ) (hr : 0 < r) (hD : ball x r ⊆ (j.e i).target)
    (D : HilbertDeformation (𝕜 := ℂ) W U F) [FiniteDimensional ℝ D.Harmonic]
    (a : D.Harmonic →ₗ[ℂ] cycles (asField H))
    (B : U →L[ℂ] U →L[ℂ] F)
    (solution : U → Prop) [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]
    (act : W × U → U)
    (eqn : ∀ᶠ y in 𝓝 (0 : U), solution y ↔ D.residual y + B y y = 0)
    (invariant : ∀ᶠ p in 𝓝 (0 : W × U), solution (act p) ↔ solution p.2)
    (identity : ∀ y, act (0,y) = y)
    (smooth : ContDiffAt ℂ 2 act 0)
    (actionD : HasFDerivAt act (D.gauge.coprod (ContinuousLinearMap.id ℂ U)) 0)
    (groupChart : OpenPartialHomeomorph Q W) (hone : (1 : Q) ∈ groupChart.source)
    (hzero : groupChart 1 = 0)
    (compat : ∀ b ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm b • z : Subtype solution).val = act (b,z.val))
    (hsol : solution 0) (hfree : ∀ g : Q, g • (⟨0,hsol⟩ : Subtype solution) = ⟨0,hsol⟩ → g = 1)
    (π : MulAction.orbitRel.Quotient Q (Subtype solution) → SolutionClass P)
    (hπ : π (orbitMk (G := Q) ⟨0,hsol⟩) = Quot.mk _ (reference H))
    (hEval : ∀ z ∈ ball x r, ∃ ev : U →L[ℂ] (Fin n → ℂ),
      (∀ t, ev (D.harmonicInclusion t) = C.B.equivFun ((a t).val.2 i z)) ∧
      ∀ᶠ y in 𝓝 (0 : U), ∀ hy : solution y, ∃ (S : CurveSolution P) (A : L ≃ₗ[ℂ] L),
        Quot.mk _ S = π (orbitMk (G := Q) ⟨y,hy⟩) ∧ (∀ v w, A ⁅v,w⁆ = ⁅A v,A w⁆) ∧
        C.B.equivFun (H.phi i z) + ev y = C.B.equivFun (A (S.phi i z))) :
    ∃ c : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Q (Subtype solution)) D.Harmonic,
      0 ∈ c.target ∧ c.symm 0 = orbitMk (G := Q) (⟨0,hsol⟩ : Subtype solution) ∧
      π (c.symm 0) = Quot.mk _ (reference H) ∧
      (∃ p : U → D.Harmonic, ContDiffAt ℂ 2 p 0 ∧
        ∀ᶠ y : Subtype solution in 𝓝 ⟨0,hsol⟩, c (orbitMk (G := Q) y) = p y.val) ∧
      (∃ σ : D.Harmonic → U, σ 0 = 0 ∧ ContDiffAt ℂ 2 σ 0 ∧
        HasFDerivAt σ D.harmonicInclusion 0 ∧
        ∀ u ∈ c.target, ∃ hu : solution (σ u), c.symm u = orbitMk (G := Q) ⟨σ u,hu⟩) ∧
      ∀ ξ : RealTangent j, HasFDerivAt (fun t => phiMu P ξ (π (c.symm t)))
          (((omegaB H (thetaClass H ξ)).restrictScalars ℝ).comp
            (harmonicClass H D a)).toContinuousLinearMap 0 := by
  obtain ⟨c,hc,h0,⟨σ,hs,hsm,hd,hq⟩,hp⟩ := polynomial_orbit_chart D B solution act eqn
    invariant identity smooth actionD groupChart hone hzero compat hsol hfree
  obtain ⟨s,_,_,hdiff⟩ := finite_point_criterion (C := C) (Y := Y) (E := ↥D.Harmonic)
    j i x r hr hD
  refine ⟨c,hc,h0,(congrArg π h0).trans hπ,hp,⟨σ,hs,hsm,hd,hq⟩,?_⟩
  apply hdiff H (π ∘ c.symm) (harmonicClass H D a)
  intro z
  obtain ⟨ev,ha,rep⟩ := hEval z.val.val z.val.property
  apply section_point_jet H D a i z.val.val ev ha solution π rep σ hs hd c.symm
  filter_upwards [c.open_target.mem_nhds hc] with t ht
  exact hq t ht

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
