import ComplexFiberBundle.Geometry.HodgeVariation.VerticalExtension
import ComplexFiberBundle.Geometry.HodgeVariation.VerticalRelative
import ComplexFiberBundle.Geometry.HodgeVariation.VerticalFamily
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

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {A H K : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (M : B → DolbeaultGaugeModel A H K Y) (φ : K)
    (e : E ≃L[ℂ] H × K) (grp : G → Aˣ)


omit [CompleteSpace G] [CompleteSpace A] in
/-- For the moving Dolbeault equation one can prescribe the ambient
base map, solve throughout an open neighborhood and retain all the
original coefficients on the reduced analytic parameter. -/
theorem dolbeault_extend (h : HolomorphicOperators M)
    (hc : (M 0).dbar φ = 0)
    (hr : D.residual =
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ).comp e.toContinuousLinearMap)
    {T : Parameter} {t : T.Pts} (b : Coord T.dim → B) (v : T.Pts → E)
    (hb : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ b z)
    (hv : ParamAt T v t) (h₀ : (b t.val,v t) = 0)
    (hF : ∀ᶠ y in 𝓝 t, (M (b y.val)).Equation φ e (v y) = 0) :
    ∃ u : Coord T.dim → E,
      (∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ u z ∧ (M (b z)).Equation φ e (u z) = 0) ∧
      ∀ᶠ y in 𝓝 t, u y.val = v y := by
  let S := D.Normal.subtypeL.comp D.normalResidual.symm.toContinuousLinearMap
  have hS (y : Y) : D.residual (S y) = y := D.normalResidual.apply_symm_apply y
  exact extend_solution (F := relation M φ e) ((M 0).equation_atZero φ e hc)
    (relation_smooth M φ e h) (relation_derivative D M φ e h hr) S hS b v hb hv h₀ hF

/-- The parameterized bounded Dolbeault equation has a finite-dimensional
open family of genuine solutions versal for reduced coefficient germs,
with the representing vertical gauge and parameter map both holomorphic. -/
theorem dolbeault_open_family [FiniteDimensional ℂ B] [FiniteDimensional ℂ D.Harmonic]
    (h : HolomorphicOperators M)
    (hc : (M 0).dbar φ = 0)
    (hr : D.residual =
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ).comp e.toContinuousLinearMap)
    (hg : grp 0 = 1) (hd : ContDiffAt ℂ 1 (fun g => (grp g : A)) 0)
    (i : G →L[ℂ] A) (di : HasFDerivAt (fun g => (grp g : A)) (-i) 0)
    (hi : D.gauge = (M 0).gaugeInCoordinates φ e i) :
    ∃ (n : ℕ) (U : Set (Coord n)) (ho : IsOpen U) (_ : (0 : Coord n) ∈ U)
      (s : Coord n → B × E),
      s 0 = 0 ∧ (∀ z ∈ U, DifferentiableAt ℂ s z ∧ (M (s z).1).Equation φ e (s z).2 = 0) ∧
      ∀ (T : Parameter) (t : T.Pts) (v : T.Pts → B × E),
        v t = 0 → ParamAt T v t → (∀ᶠ y in 𝓝 t, (M (v y).1).Equation φ e (v y).2 = 0) →
          ∃ (k : T.Pts → (openParam U ho).Pts) (g : T.Pts → G),
            (k t).val = 0 ∧ g t = 0 ∧ ParamAt T (fun y => (k y).val) t ∧ ParamAt T g t ∧
            ∀ᶠ y in 𝓝 t,
              (s (k y).val).1 = (v y).1 ∧
              (M (s (k y).val).1).actInCoordinates φ e (grp (g y)) (s (k y).val).2 = (v y).2 := by
  obtain ⟨n,U,ho,h₀,s,hs,hsol,hlift⟩ := open_family D _
    (dolbeault_vertical_equation D M φ e grp h hc hr hg hd i di hi)
  refine ⟨n,U,ho,h₀,s,hs,hsol,?_⟩
  intro T t v hv ha hF
  obtain ⟨k,g,hk,hg,hk',hg',he⟩ := hlift T t v hv ha hF
  refine ⟨k,g,hk,hg,hk',hg',?_⟩
  filter_upwards [he] with y hy
  have h₂ := congrArg Prod.snd hy.2
  exact ⟨hy.1,h₂⟩

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
