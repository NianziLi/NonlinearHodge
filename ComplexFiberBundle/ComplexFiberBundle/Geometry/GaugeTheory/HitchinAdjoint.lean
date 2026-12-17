import ComplexFiberBundle.Topology.Surfaces.CompactSurfaceStokes
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Lie.TraceForm

/-! # Integrated adjoint identity in the semisimple Hitchin deformation complex -/

noncomputable section

open Complex Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace NonlinearHodge.PaperGeometry.HitchinMetric

local notation "ℙ" => ℝ × ℝ
local notation "e₁" => ((1,0) : ℙ)
local notation "e₂" => ((0,1) : ℙ)

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The first real component of the (1,0) part in a holomorphic
coordinate x + iy. Its second real component is i times the first. -/
def type10First (u v : G) : G := (2 : ℂ)⁻¹ • (u - I • v)

private theorem inner_type10 (dx dy ux uy : G) :
    I * (⟪type10First dx dy, ux⟫_ℂ + ⟪I • type10First dx dy, uy⟫_ℂ) =
      ⟪dx, I • type10First ux uy⟫_ℂ - ⟪dy, type10First ux uy⟫_ℂ := by
  simp only [type10First, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    map_inv₀, map_ofNat, conj_I]
  linear_combination ((⟪dy, ux⟫_ℂ - I * ⟪dy, uy⟫_ℂ) / 2) * I_mul_I

/-- The Higgs contribution to the degree-one adjoint in a unitary
coordinate, with the (0,1) coefficient adjoint to the (1,0)
coefficient. -/
theorem inner_higgsWedge_of_adjoint (a aStar : G → G)
    (adjoint : ∀ z u, ⟪aStar z, u⟫_ℂ = ⟪z, a u⟫_ℂ) (z ux uy : G) :
    ⟪aStar z, ux⟫_ℂ + ⟪(-I) • aStar z, uy⟫_ℂ =
      I * ⟪z, a uy - I • a ux⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right, inner_sub_right, map_neg, conj_I, neg_neg, adjoint]
  linear_combination ⟪z, a ux⟫_ℂ * I_mul_I

section Cartan

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- Identify the metric fiber with a complex Lie algebra carrying a
Cartan involution and its positive Killing-form pairing. -/
structure CartanKillingMetric (G : Type*) (𝔤 : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [LieRing 𝔤] [LieAlgebra ℂ 𝔤] where
  coordinates : G ≃ₗ[ℂ] 𝔤
  conjugation : 𝔤 →ₛₗ[starRingEnd ℂ] 𝔤
  square : ∀ z, conjugation (conjugation z) = z
  preserves_lie : ∀ z w, conjugation ⁅z,w⁆ = ⁅conjugation z,conjugation w⁆
  inner_eq : ∀ z w, ⟪z,w⟫_ℂ = -_root_.killingForm ℂ 𝔤 (conjugation (coordinates z)) (coordinates w)

/-- The action of a Lie algebra coefficient on the metric fiber. -/
def CartanKillingMetric.action (h : CartanKillingMetric G 𝔤) (θ : 𝔤) (z : G) : G :=
  h.coordinates.symm ⁅θ, h.coordinates z⁆

/-- The adjoint of ad(θ) is ad(θ*), with θ* the negative Cartan
conjugate. This is the Lie-algebra form of the coefficient adjoint
identity used in the Higgs Kähler identities. -/
theorem CartanKillingMetric.inner_adjoint_lie (h : CartanKillingMetric G 𝔤) (θ : 𝔤) (z u : G) :
    ⟪h.action (-h.conjugation θ) z,u⟫_ℂ = ⟪z,h.action θ u⟫_ℂ := by
  simp only [h.inner_eq, action, LinearEquiv.apply_symm_apply]
  rw [h.preserves_lie, map_neg, h.square, neg_lie, map_neg, LinearMap.neg_apply, neg_neg]
  exact LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 θ (h.conjugation (h.coordinates z))
    (h.coordinates u)

end Cartan

section Derivative

variable [NormedSpace ℝ G]
private theorem inner_fderiv {f g : ℙ → G} {x : ℙ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : ℙ) :
    fderiv ℝ (fun z => ⟪f z, g z⟫_ℂ) x v =
      ⟪fderiv ℝ f x v, g x⟫_ℂ + ⟪f x, fderiv ℝ g x v⟫_ℂ := by
  rw [(hf.hasFDerivAt.inner ℂ hg.hasFDerivAt).fderiv]
  simp [add_comm]

omit [NormedSpace ℝ G] in
private theorem inner_covariant (D : G →L[ℂ] G)
    (metric : ∀ f g, ⟪D f, g⟫_ℂ + ⟪f, D g⟫_ℂ = 0) (f g df dg : G) :
    ⟪df, g⟫_ℂ + ⟪f, dg⟫_ℂ = ⟪df + D f, g⟫_ℂ + ⟪f, dg + D g⟫_ℂ := by
  simp only [inner_add_left, inner_add_right]
  calc
    _ = ⟪df, g⟫_ℂ + ⟪f, dg⟫_ℂ + (⟪D f, g⟫_ℂ + ⟪f, D g⟫_ℂ) := by rw [metric, add_zero]
    _ = _ := by abel

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- Holomorphic chart data for the degree-zero to degree-one adjoint
identity. The pairings are densities relative to dx ∧ dy. The conformal
factor cancels between the one-form metric and the volume, and between
contraction of a top form and the volume. -/
structure AdjointChartAt (primitiveX primitiveY : ℙ → ℂ)
    (oneDensity topDensity : ℂ) (x : ℙ) where
  sectionMap : ℙ → G
  formX : G
  formY : G
  projected : ℙ → G
  projected_at : projected x = type10First formX formY
  section_diff : DifferentiableAt ℝ sectionMap x
  projected_diff : DifferentiableAt ℝ projected x
  projectedY_diff : DifferentiableAt ℝ (fun z => I • projected z) x
  connectionX : G →L[ℂ] G
  connectionY : G →L[ℂ] G
  metricX : ∀ f g, ⟪connectionX f, g⟫_ℂ + ⟪f, connectionX g⟫_ℂ = 0
  metricY : ∀ f g, ⟪connectionY f, g⟫_ℂ + ⟪f, connectionY g⟫_ℂ = 0
  higgs : 𝔤
  killingMetric : CartanKillingMetric G 𝔤
  primitiveX_eq : primitiveX =ᶠ[𝓝 x] fun z => ⟪sectionMap z, projected z⟫_ℂ
  primitiveY_eq : primitiveY =ᶠ[𝓝 x] fun z => ⟪sectionMap z, I • projected z⟫_ℂ
  one_eq :
    let dz := type10First (fderiv ℝ sectionMap x e₁ + connectionX (sectionMap x))
      (fderiv ℝ sectionMap x e₂ + connectionY (sectionMap x))
    oneDensity = ⟪dz + killingMetric.action (-killingMetric.conjugation higgs) (sectionMap x), formX⟫_ℂ +
      ⟪I • dz + (-I) • killingMetric.action (-killingMetric.conjugation higgs) (sectionMap x), formY⟫_ℂ
  top_eq : topDensity =
    I * ⟪sectionMap x, fderiv ℝ (fun z => I • projected z) x e₁ + connectionX (I • projected x) -
      (fderiv ℝ projected x e₂ + connectionY (projected x)) +
      killingMetric.action higgs formY - I • killingMetric.action higgs formX⟫_ℂ

/-- The pointwise integration-by-parts identity, with its boundary
term as the differential of the Hermitian pairing one-form. -/
theorem AdjointChartAt.exterior_eq {a b : ℙ → ℂ} {one top : ℂ} {x : ℙ}
    (D : AdjointChartAt (G := G) (𝔤 := 𝔤) a b one top x) :
    SurfaceStokes.exteriorCoefficient a b x = I * (one - top) := by
  set dx := fderiv ℝ D.sectionMap x e₁ + D.connectionX (D.sectionMap x)
  set dy := fderiv ℝ D.sectionMap x e₂ + D.connectionY (D.sectionMap x)
  set px := fderiv ℝ (fun z => I • D.projected z) x e₁ + D.connectionX (I • D.projected x)
  set py := fderiv ℝ D.projected x e₂ + D.connectionY (D.projected x)
  have boundary : SurfaceStokes.exteriorCoefficient a b x =
      (⟪dx, I • D.projected x⟫_ℂ - ⟪dy, D.projected x⟫_ℂ) +
        ⟪D.sectionMap x, px - py⟫_ℂ := by
    rw [SurfaceStokes.exteriorCoefficient, D.primitiveX_eq.fderiv_eq, D.primitiveY_eq.fderiv_eq,
      inner_fderiv (f := D.sectionMap) (g := D.projected) D.section_diff D.projected_diff,
      inner_fderiv (f := D.sectionMap) (g := fun z => I • D.projected z) D.section_diff D.projectedY_diff,
      inner_covariant D.connectionX D.metricX (D.sectionMap x) (I • D.projected x)
        (fderiv ℝ D.sectionMap x e₁) (fderiv ℝ (fun z => I • D.projected z) x e₁),
      inner_covariant D.connectionY D.metricY (D.sectionMap x) (D.projected x)
        (fderiv ℝ D.sectionMap x e₂) (fderiv ℝ D.projected x e₂)]
    change (⟪dx, I • D.projected x⟫_ℂ + ⟪D.sectionMap x, px⟫_ℂ) -
      (⟪dy, D.projected x⟫_ℂ + ⟪D.sectionMap x, py⟫_ℂ) = _
    rw [inner_sub_right]
    abel
  let chernDensity := ⟪type10First dx dy, D.formX⟫_ℂ + ⟪I • type10First dx dy, D.formY⟫_ℂ
  let higgsDensity :=
    ⟪D.sectionMap x, D.killingMetric.action D.higgs D.formY - I • D.killingMetric.action D.higgs D.formX⟫_ℂ
  let topChern := ⟪D.sectionMap x, px - py⟫_ℂ
  have chern : I * chernDensity =
      ⟪dx, I • type10First D.formX D.formY⟫_ℂ - ⟪dy, type10First D.formX D.formY⟫_ℂ :=
    inner_type10 dx dy D.formX D.formY
  have higgs := inner_higgsWedge_of_adjoint (D.killingMetric.action D.higgs)
    (D.killingMetric.action (-D.killingMetric.conjugation D.higgs))
    (D.killingMetric.inner_adjoint_lie D.higgs) (D.sectionMap x) D.formX D.formY
  have hOne := D.one_eq
  let adjointTerm := D.killingMetric.action (-D.killingMetric.conjugation D.higgs) (D.sectionMap x)
  change one = ⟪type10First dx dy + adjointTerm, D.formX⟫_ℂ +
    ⟪I • type10First dx dy + (-I) • adjointTerm, D.formY⟫_ℂ at hOne
  have one_eq : one = chernDensity + I * higgsDensity := by
    calc
      one = chernDensity +
          (⟪adjointTerm, D.formX⟫_ℂ + ⟪(-I) • adjointTerm, D.formY⟫_ℂ) := by
        simp only [inner_add_left] at hOne
        refine hOne.trans ?_
        dsimp only [chernDensity]
        abel
      _ = _ := congrArg (fun a => chernDensity + a) higgs
  have hTop := D.top_eq
  change top = I * ⟪D.sectionMap x,
    px - py + D.killingMetric.action D.higgs D.formY - I • D.killingMetric.action D.higgs D.formX⟫_ℂ at hTop
  have top_eq : top = I * (topChern + higgsDensity) := by
    refine hTop.trans ?_
    simp only [topChern, higgsDensity, inner_add_right, inner_sub_right]
    ring
  calc
    _ = (⟪dx, I • D.projected x⟫_ℂ - ⟪dy, D.projected x⟫_ℂ) + topChern := boundary
    _ = I * chernDensity + topChern := by rw [D.projected_at, chern]
    _ = I * ((chernDensity + I * higgsDensity) - I * (topChern + higgsDensity)) := by
      linear_combination topChern * I_mul_I
    _ = I * (one - top) :=
      congrArg (fun a : ℂ => I * a) (congrArg₂ (fun u v : ℂ => u - v) one_eq.symm top_eq.symm)

end Derivative

section Integration

open SurfaceStokes

variable {X A B E U F : Type*}
  [TopologicalSpace X] [ChartedSpace ℙ X]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [NormedSpace ℝ G]
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- The geometric identifications of the two L² pairings with their
densities on a compact curve. The first density pairs D′z with u.
The top-form density is the contraction by iΛ paired with z. -/
structure AdjointIntegrationData (L : Linearization E U F)
    (C : ChartIntegration (X := X) (A := A) (B := B))
    (oneFormPairing : U →L[ℝ] U →L[ℝ] ℝ) (twoFormTest : E → F →L[ℝ] ℝ) where
  primitive : E → U → A
  oneDensity : E → U → B
  topDensity : E → F → B
  chart : ∀ z u i x, x ∈ (chartAt ℙ i).target →
    Nonempty (AdjointChartAt (G := G) (𝔤 := 𝔤)
      (chartOne i (C.oneValue (primitive z u)) e₁)
      (chartOne i (C.oneValue (primitive z u)) e₂)
      (chartTwo i (C.twoValue (oneDensity z u)) x)
      (chartTwo i (C.twoValue (topDensity z (L.Ddoubleprime u))) x) x)
  integrated_one : ∀ z u, (C.integrate (oneDensity z u)).re = oneFormPairing (L.Dprime z) u
  integrated_top : ∀ z f, (C.integrate (topDensity z f)).re = twoFormTest z f

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,ℙ) ∞ X]
variable {L : Linearization E U F} {C : ChartIntegration (X := X) (A := A) (B := B)}
  {oneFormPairing : U →L[ℝ] U →L[ℝ] ℝ} {twoFormTest : E → F →L[ℝ] ℝ}

/-- Stokes kills the covariant integration-by-parts boundary term. -/
theorem AdjointIntegrationData.integrals_eq
    (m : AdjointIntegrationData (G := G) (𝔤 := 𝔤) L C oneFormPairing twoFormTest) (z : E) (u : U) :
    C.integrate (m.oneDensity z u) = C.integrate (m.topDensity z (L.Ddoubleprime u)) := by
  let w := m.topDensity z (L.Ddoubleprime u)
  have hboundary : C.exterior (m.primitive z u) - I • (m.oneDensity z u - w) = 0 := by
    apply C.top_ext
    intro i x hx
    obtain ⟨localData⟩ := m.chart z u i x hx
    rw [map_sub, map_smul, map_sub]
    change chartTwo i (C.twoValue (C.exterior (m.primitive z u))) x -
      I * (chartTwo i (C.twoValue (m.oneDensity z u)) x - chartTwo i (C.twoValue w) x) = 0
    rw [C.chart_exterior i _ x hx, localData.exterior_eq, sub_self]
  have h := C.integral_exterior (m.primitive z u)
  rw [sub_eq_zero.mp hboundary, map_smul, map_sub, smul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)

/-- The integrated Higgs adjoint identity on the domain of the
deformation operators. This is the Green identity in the stable
Hitchin kernel argument. -/
theorem AdjointIntegrationData.green
    (m : AdjointIntegrationData (G := G) (𝔤 := 𝔤) L C oneFormPairing twoFormTest) (z : E) (u : U) :
    twoFormTest z (L.Ddoubleprime u) = oneFormPairing (L.Dprime z) u := by
  rw [← m.integrated_top, ← m.integrated_one, m.integrals_eq]

/-- Supply the integrated adjoint identity from the curve charts in the
stable degree-zero kernel proof. -/
def AdjointIntegrationData.stabilityData
    (m : AdjointIntegrationData (G := G) (𝔤 := 𝔤) L C oneFormPairing twoFormTest)
    (positive : ∀ u, oneFormPairing u u = 0 → u = 0)
    (stable : Function.Injective L.Dprime) : L.StabilityData where
  oneFormPairing := oneFormPairing
  twoFormTest := twoFormTest
  green := m.green
  positive := positive
  stable := stable

end Integration

end NonlinearHodge.PaperGeometry.HitchinMetric
