import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamAnalytic
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamComplete
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamPairing
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamSmoothTwist

/-! # Semisimple reconstruction for two given total spaces

We work on smooth loci. The local hyperkähler, gauge and potential data
are in the variation atlas and its smooth patches. The flat family and
the fiberwise correspondence compatible with local markings are inputs.
The comparison of total spaces, including identification of the given
connection, is a conclusion.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

open CategoryTheory RelativeSymplectic

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "JX" => 𝓘(ℂ,X.model)
local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)

local notation "JS" => 𝓘(ℂ,S.model)
local notation "Vπ" z => TangentSequence.Vertical (E := X.model) (B := S.model) π z
local notation "dπ" z => TangentSequence.projection (E := X.model) (B := S.model) π z

/-- All formulas use the given flat lift τ and the original Higgs field
of D. The symplectic term is pinned down by the orthogonality condition. -/
structure DeRhamReconstruction : Prop where
  intrinsic : SmoothReconstruction a
  smooth : ContMDiff ID IX ∞ G.comparison ∧ ContMDiff IX ID ∞ G.comparison.symm
  analytic : G.AnalyticFiberCoordinates → ContMDiff ID IX ω G.comparison ∧
    ContMDiff IX ID ω G.comparison.symm
  biholomorphic : MDifferentiable JA JX (G.bettiMap h) ∧
    MDifferentiable JX JA (G.biholomorph h).symm
  projection : ∀ x, π (G.comparison x) = D.projection x
  connection : ∀ x μ, G.differential h x ((a.descend x).gm.val μ) = (τ (G.comparison x)).val μ
  complex : ∀ x v, G.differential h x ((a.descend x).totalA v) = Complex.I • G.differential h x v
  effective : ∀ x, (∀ v, G.pullI h x v = Complex.I • v) ↔ Subsingleton (NativeVertical D x)
  twist : ∀ x (v : NativeVertical D x), G.beta h x (G.verticalEquiv h x v) =
    (Real.sqrt 2)⁻¹ • (v + G.pullI h x (Complex.I • v))
  isometry : ∀ x (v w : Vπ (G.comparison x)),
    (a.descend x).metric (G.beta h x v) (G.beta h x w) =
      (a.descend x).metric ((G.verticalEquiv h x).symm v) ((G.verticalEquiv h x).symm w)
  smooth_twist : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → D.total.carrier} {t : U} (c : ∀ y, Vπ (G.comparison (f y))),
    SmoothVerticalAt 𝓘(ℝ,U) f (fun y => G.beta h (f y) (c y)) t ↔
      G.SmoothExternalVerticalAt 𝓘(ℝ,U) f c t
  closed : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → X.carrier} {t : U}, ContMDiffAt 𝓘(ℝ,U) IX ∞ f t →
      ContDiffAt ℝ ∞ (G.omegaAlong h f) t ∧
        ∀ b c d, exterior (G.omegaAlong h f) t b c d = 0
  vertical : ∀ x (v w : Vπ (G.comparison x)), G.omega h (G.comparison x) v.val w.val =
    (a.descend x).metric (G.beta h x (Complex.I • v)) (G.beta h x w)
  orthogonal : ∀ x (μ : S.model) (v : X.model), v = (G.symplecticLift h x).val μ ↔
    (dπ (G.comparison x)) v = μ ∧
      ∀ w : Vπ (G.comparison x), G.omega h (G.comparison x) v w.val = 0
  dbar : ∀ x μ, G.antiPart h x μ = Complex.I • G.pullI h x (verticalHiggs D x μ)
  inverse_dbar : ∀ x μ, verticalHiggs D x μ = -(Complex.I • G.pullI h x (G.antiPart h x μ))
  recover_connection : ∀ x μ, (τ (G.comparison x)).val μ = (G.symplecticLift h x).val μ +
    (2 * Real.sqrt 2) • ((G.beta h x).symm (verticalHiggs D x μ)).val
  recover_higgs : ∀ x μ, verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • G.beta h x
    (Splittings.difference (G.symplecticLift h x) (τ (G.comparison x)) μ)
  unique_connection : ∀ x μ (v : X.model), v = (τ (G.comparison x)).val μ ↔
    (dπ (G.comparison x)) v = μ ∧ G.Pairing h x v (verticalHiggs D x μ)
  unique_higgs : ∀ x μ (b : NativeVertical D x),
    b = verticalHiggs D x μ ↔ G.Pairing h x ((τ (G.comparison x)).val μ) b
  products : (G.products h).core = A.core
  complete : PlaqueAtlas.SmoothComplete (X := a.bettiSpace h) (B := S)
    (f := a.bettiProjection h) (a.bettiLift h)
  real_complete : ∀ γ : ℝ → S.carrier,
    (∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) ∞ γ t) →
    ∀ x : D.total.carrier, D.projection x = γ 0 →
      ProperHorizontalLift.LiftTo (I := ID) D.projection γ (a.gmVelocity γ) 0 1 x
  transport : ∀ {s t : FundamentalGroupoid S.carrier} (γ : s ⟶ t)
    (x : {x // D.projection x = s.as}),
    G.fiber t.as ((G.bundle h).geometricTransport γ x) =
      (A.toCompleteBundle A.projection_holomorphic).geometricTransport γ (G.fiber s.as x)

/-- Conditional smooth-locus form of Theorems 1.16 and 6.32. -/
theorem theorem_1_16_semisimple_deRham : DeRhamReconstruction G h where
  intrinsic := theorem_6_32_semisimple_of_atlas a h
  smooth := ⟨(G.smoothComparison h).contMDiff,by
    have e : G.comparison.symm = ⇑(G.smoothComparison h).symm := by
      funext z
      apply G.comparison.injective
      exact (G.comparison.apply_symm_apply z).trans ((G.smoothComparison h).apply_symm_apply z).symm
    rw [e]
    exact (G.smoothComparison h).symm.contMDiff⟩
  analytic hc := ⟨G.comparison_analytic hc,G.inverse_analytic h hc⟩
  biholomorphic := ⟨G.holomorphic h,G.inverse_holomorphic h⟩
  projection := G.over
  connection := G.differential_gm h
  complex := G.differential_complex h
  effective := G.pullI_effective h
  twist := G.beta_formula h
  isometry := G.beta_isometric h
  smooth_twist _ := G.beta_smooth_iff h
  closed hf := G.omega_closed h hf
  vertical := G.omega_vertical h
  orthogonal := G.symplectic_iff h
  dbar := G.dbar h
  inverse_dbar := G.recover_dbar h
  recover_connection := G.recover_connection h
  recover_higgs := G.recover_higgs h
  unique_connection := G.connection_iff h
  unique_higgs := G.higgs_iff h
  products := G.products_core h
  complete := G.complete h
  real_complete := G.gm_complete h
  transport := G.fiber_transport h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
