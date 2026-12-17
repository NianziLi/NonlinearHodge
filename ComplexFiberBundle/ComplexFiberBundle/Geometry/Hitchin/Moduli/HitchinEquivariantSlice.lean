import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinFiniteOrbitSlice

/-! # Equivariance of the implicit Hitchin slice -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section GraphNaturality

variable {U N U' N' F F' : Type*}
  [Zero U] [Zero N] [Zero U'] [Zero N'] [Zero F] [Zero F']
  [TopologicalSpace U] [TopologicalSpace N] [TopologicalSpace U'] [TopologicalSpace N']

/-- The graph uniqueness identifies two solutions under maps that
preserve the local equation. This applies to changes of gauge and to
inclusions between two Sobolev completions. -/
theorem implicit_graph_natural
    (residual : U × N → F) (residual' : U' × N' → F')
    (correction : U → N) (correction' : U' → N')
    (base : U → U') (normal : N → N')
    (base_near : Tendsto base (𝓝 0) (𝓝 0))
    (normal_near : Tendsto normal (𝓝 0) (𝓝 0))
    (correction_near : Tendsto correction (𝓝 0) (𝓝 0))
    (solved : ∀ᶠ u in 𝓝 (0 : U), residual (u,correction u) = 0)
    (uniqueness : ∀ᶠ p in 𝓝 ((0,0) : U' × N'),
      residual' p = 0 ↔ p.2 = correction' p.1)
    (maps_zero : ∀ᶠ p in 𝓝 ((0,0) : U × N),
      residual p = 0 → residual' (base p.1,normal p.2) = 0) :
    (fun u => correction' (base u)) =ᶠ[𝓝 (0 : U)] fun u => normal (correction u) := by
  have sourceNear : Tendsto (fun u : U => (u,correction u)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds correction_near
  have targetNear : Tendsto (fun u : U => (base u,normal (correction u))) (𝓝 0) (𝓝 (0,0)) :=
    base_near.prodMk_nhds (normal_near.comp correction_near)
  filter_upwards [sourceNear.eventually maps_zero, targetNear.eventually uniqueness, solved]
    with u hm hu hs
  exact (hu.mp (hm hs)).symm

end GraphNaturality

section EquivariantSolutionProduct

variable {𝕜 : Type*} [RCLike 𝕜]
variable {G U N E F K : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [CompleteSpace N]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SMul K U] [SMul K N]
  [ContinuousConstSMul K U] [ContinuousConstSMul K N]

/-- A stabilizer preserving the transverse equation preserves its
implicit graph, and hence the resulting section of the solution
product. -/
theorem exists_equivariant_solution_product {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (act : G × E → E) (preSlice : U × N → E) (solution : E → Prop)
    (residual : U × N → F) (e : N ≃L[𝕜] F)
    (atZero : residual (0,0) = 0) (residual_smooth : ContDiffAt 𝕜 n residual (0,0))
    (residual_derivative : HasFDerivAt residual
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 U N)) (0,0))
    (L : (G × (U × N)) ≃L[𝕜] E)
    (chart_smooth : ContDiffAt 𝕜 n (fun p : G × (U × N) => act (p.1,preSlice p.2)) 0)
    (chart_derivative : HasFDerivAt (fun p => act (p.1,preSlice p.2)) L.toContinuousLinearMap 0)
    (equation : ∀ᶠ p : G × (U × N) in 𝓝 0, solution (act (p.1,preSlice p.2)) ↔ residual p.2 = 0)
    (identity : ∀ᶠ p : U × N in 𝓝 0, act (0,preSlice p) = preSlice p)
    (transform : K → E → E)
    (fixesU : ∀ h : K, h • (0 : U) = 0) (fixesN : ∀ h : K, h • (0 : N) = 0)
    (preserves_equation : ∀ h : K, ∀ᶠ p in 𝓝 ((0,0) : U × N),
      residual p = 0 → residual (h • p.1,h • p.2) = 0)
    (equivariant_chart : ∀ h : K, ∀ᶠ p in 𝓝 ((0,0) : U × N),
      preSlice (h • p.1,h • p.2) = transform h (preSlice p)) :
    ∃ P : SolutionProduct n act solution (preSlice (0,0))
      (L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp
        (ContinuousLinearMap.inl 𝕜 U N))),
      ∀ h : K, (fun u => P.sectionMap (h • u)) =ᶠ[𝓝 (0 : U)]
        fun u => transform h (P.sectionMap u) := by
  obtain ⟨φ, origin, smooth, derivative, solved, graph⟩ :=
    exists_implicit_graph hn residual e atZero residual_smooth residual_derivative
  obtain ⟨P,P_section⟩ := exists_solution_product_of_graph hn act preSlice solution residual φ
    origin smooth derivative solved graph L chart_smooth chart_derivative equation identity
  have φ_near : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, origin] using smooth.continuousAt
  refine ⟨P,?_⟩
  intro h
  have u_near : Tendsto (fun u : U => h • u) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, fixesU h] using (continuous_const_smul h).continuousAt (x := (0 : U))
  have n_near : Tendsto (fun v : N => h • v) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, fixesN h] using (continuous_const_smul h).continuousAt (x := (0 : N))
  have equiv := implicit_graph_natural residual residual φ φ (fun u => h • u) (fun v => h • v)
    u_near n_near φ_near solved graph (preserves_equation h)
  have chart_near : Tendsto (fun u : U => (u,φ u)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds φ_near
  filter_upwards [equiv, chart_near.eventually (equivariant_chart h)] with u he hchart
  change φ (h • u) = h • φ u at he
  rw [P_section]
  change preSlice (h • u,φ (h • u)) = transform h (preSlice (u,φ u))
  rw [he]
  exact hchart

end EquivariantSolutionProduct

section OrbitQuotient

variable {𝕜 : Type*} [RCLike 𝕜]
variable {G U N E F Q : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [CompleteSpace N]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
  {solution : E → Prop} [MulAction Q E] [MulAction Q (Subtype solution)]
  [ProperSMul Q (Subtype solution)]

variable (preSlice : U × N → E) (hx : solution (preSlice (0,0)))
local notation "x₀" => (Subtype.mk (preSlice (0,0)) hx : Subtype solution)
local notation "Γ" => MulAction.stabilizer Q x₀

/-- An equivariant transverse equation and configuration chart give
the finite-stabilizer quotient chart with the section chosen by the
implicit function theorem. -/
theorem exists_finite_orbit_chart_of_equivariant_equation
    [Finite Γ] [MulAction Γ U] [SMul Γ N]
    [ContinuousConstSMul Γ U] [ContinuousConstSMul Γ N]
    (act : G × E → E) (residual : U × N → F) (e : N ≃L[𝕜] F)
    (atZero : residual (0,0) = 0) (residual_smooth : ContDiffAt 𝕜 2 residual (0,0))
    (residual_derivative : HasFDerivAt residual
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 U N)) (0,0))
    (L : (G × (U × N)) ≃L[𝕜] E)
    (chart_smooth : ContDiffAt 𝕜 2 (fun p : G × (U × N) => act (p.1,preSlice p.2)) 0)
    (chart_derivative : HasFDerivAt (fun p => act (p.1,preSlice p.2)) L.toContinuousLinearMap 0)
    (equation : ∀ᶠ p : G × (U × N) in 𝓝 0, solution (act (p.1,preSlice p.2)) ↔ residual p.2 = 0)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    (ambient_action : ∀ g : Q, ∀ z : Subtype solution, ((g • z : Subtype solution) : E) = g • (z : E))
    (fixesU : ∀ h : Γ, h • (0 : U) = 0) (fixesN : ∀ h : Γ, h • (0 : N) = 0)
    (preserves_equation : ∀ h : Γ, ∀ᶠ p in 𝓝 ((0,0) : U × N),
      residual p = 0 → residual (h • p.1,h • p.2) = 0)
    (equivariant_chart : ∀ h : Γ, ∀ᶠ p in 𝓝 ((0,0) : U × N),
      preSlice (h • p.1,h • p.2) = (h : Q) • preSlice p) :
    ∃ P : SolutionProduct 2 act solution (preSlice (0,0))
      (L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp
        (ContinuousLinearMap.inl 𝕜 U N))),
    ∃ S : Set U, ∃ A : Set (MulAction.orbitRel.Quotient Q (Subtype solution)),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen A ∧ orbitMk (G := Q) x₀ ∈ A ∧
      ∃ solved : ∀ u ∈ S, solution (P.sectionMap u),
      ∃ stable : ∀ (h : Γ) {u : U}, u ∈ S → h • u ∈ S,
      letI := invariantSliceAction S stable
      ∃ chart : MulAction.orbitRel.Quotient Γ S ≃ₜ A,
        ∀ u : S, (chart (orbitMk u) : MulAction.orbitRel.Quotient Q (Subtype solution)) =
          orbitMk (G := Q) (⟨P.sectionMap u,solved u u.property⟩ : Subtype solution) := by
  obtain ⟨P,eq⟩ := exists_equivariant_solution_product (by norm_num : 1 ≤ (2 : WithTop ℕ∞))
    act preSlice solution residual e atZero residual_smooth residual_derivative L
    chart_smooth chart_derivative equation (Eventually.of_forall fun p => identity (preSlice p))
    (fun h : Γ => fun z : E => (h : Q) • z) fixesU fixesN preserves_equation equivariant_chart
  refine ⟨P, P.exists_finite_orbit_chart hx groupChart one_mem chart_one identity compatible fixesU ?_⟩
  intro h
  filter_upwards [eq h] with u hu
  intro solved
  exact hu.trans (ambient_action (h : Q) ⟨P.sectionMap u,solved⟩).symm

end OrbitQuotient

end NonlinearHodge.PaperGeometry.HitchinSlice
