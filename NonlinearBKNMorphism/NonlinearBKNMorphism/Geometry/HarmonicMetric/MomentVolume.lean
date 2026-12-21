import NonlinearBKNMorphism.Geometry.HarmonicMetric.HarmonicFromHiggs
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DeterminantBracket
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalLevi
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Vertical Hamiltonian generators preserve the determinant density

On each fixed fiber Cartan's formula and the symmetry of the Hessian
of a moment function imply infinitesimal invariance of the Kähler
form. For a holomorphic field this gives the logarithmic determinant
equation needed by the bracket computation.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet


open VectorField Coupling Coupling.Global Graphs.Hamiltonian

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℝ V] {F : V → V} {m : V → ℝ} {z : V}
    {W : V → TwoForm V}

private theorem moment_hessian (hx : ContDiffAt ℝ 1 F z) (hw : ContDiffAt ℝ 1 W z)
    (hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ m t ∧
      ∀ a, fderiv ℝ m t a = W t ![a,F t]) :
    ContDiffAt ℝ 2 m z := by
  have hA (a : V) : ContDiffAt ℝ 1
      (fun t => (bilinear (W t) a).toContinuousLinearMap) z := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro b
    let ev : TwoForm V →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ V ℝ ![a,b]
    exact (ev.contDiff.contDiffAt.comp z hw).contDiffWithinAt
  have hd' : ∀ᶠ t in 𝓝 z, HasFDerivAt m (fderiv ℝ m t) t :=
    hd.mono fun t ht => ht.1.hasFDerivAt
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fderiv ℝ m, ⟨_,hd',fun _ h => h⟩,?_⟩
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro a
  rw [contDiffWithinAt_univ]
  exact ((hA a).clm_apply hx).congr_of_eventuallyEq (hd.mono fun t ht => ht.2 a)

private theorem moment_transport (hx : ContDiffAt ℝ 1 F z) (hw : ContDiffAt ℝ 1 W z)
    (hc : extDeriv W z = 0)
    (hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ m t ∧ ∀ a, fderiv ℝ m t a = W t ![a,F t])
    (a b : V) : fderiv ℝ (fun t => W t ![a,b]) z (F z) =
      -W z ![fderiv ℝ F z a,b] - W z ![a,fderiv ℝ F z b] := by
  let U (v : V) (_ : V) := v
  have dv (v : V) : DifferentiableAt ℝ (U v) z := differentiableAt_const _
  have hk (v : V) : lieBracket ℝ F (U v) z = -fderiv ℝ F z v := by
    simp [U,lieBracket]
  have hμ := moment_hessian hx hw hd
  have hs := hμ.isSymmSndFDerivAt (by simp)
  have hμ' : DifferentiableAt ℝ (fderiv ℝ m) z :=
    (hμ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dp (v w : V) : fderiv ℝ (pairing W F (U v)) z w =
      -fderiv ℝ (fderiv ℝ m) z w v := by
    have he : pairing W F (U v) =ᶠ[𝓝 z] -(fun t => fderiv ℝ m t v) := by
      filter_upwards [hd] with t ht
      exact (swap_two (W t) (F t) v).trans (congrArg Neg.neg (ht.2 v).symm)
    rw [he.fderiv_eq,fderiv_neg,fderiv_clm_apply hμ' (differentiableAt_const v)]
    simp
  have eq := cartan_two (hw.differentiableAt one_ne_zero) (hx.differentiableAt one_ne_zero)
    (dv a) (dv b)
  have hv : lieBracket ℝ (U a) (U b) z = 0 := by simp [lieBracket,U]
  have h0 : W z ![0,F z] = 0 := (W z).map_coord_zero 0 rfl
  rw [hc,dp,dp,hv,h0,hk,hk] at eq
  change 0 = fderiv ℝ (fun t => W t ![a,b]) z (F z) - -fderiv ℝ (fderiv ℝ m) z a b +
    -fderiv ℝ (fderiv ℝ m) z b a - bilinear (W z) (-fderiv ℝ F z a) b +
    bilinear (W z) (-fderiv ℝ F z b) a - 0 at eq
  rw [hs.eq a b,sub_add_cancel,map_neg,map_neg,LinearMap.neg_apply,LinearMap.neg_apply] at eq
  change 0 = _ - -W z ![fderiv ℝ F z a,b] + -W z ![fderiv ℝ F z b,a] - 0 at eq
  rw [swap_two (W z) _ a] at eq
  linarith

end Euclidean

open MetricChart

variable (c : ProductChart P E) (g : FiberwiseKahlerMetric P)
  {Ω : Subfibrations.TwoForm (B × E) X} {H : RealConnection B E P.f}
  (ind : Induces g H (fun x => bilinear (val Ω x)))
  (sm : Subfibrations.SmoothTwo Ω) (cl : Subfibrations.ClosedTwo Ω)

local notation "IE" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,B × E)
local instance fluxDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

def slice (t : B) (z : E) : X := c.c.symm (t,z)

omit [FiniteDimensional ℂ E] in
theorem slice_smooth {t : B} {z : E} (hz : (t,z) ∈ c.c.target) :
    ContMDiffAt IE IX ∞ (slice c t) z := by
  have hs : ContMDiffAt IE IX ∞ (fun a : E => (t,a)) z :=
    contMDiffAt_const.prodMk_space contMDiffAt_id
  exact (c.invAt hz).comp z hs

omit [FiniteDimensional ℂ E] in
theorem slice_back {t : B} {z : E} (hz : (t,z) ∈ c.c.target) (a : E) :
    Coupling.Global.D E (B × E) (slice c t) z a = (back c hz a).val := by
  let r := fun a : E => (t,a)
  have d : MDifferentiableAt IE IX r z :=
    mdifferentiableAt_const.prodMk_space mdifferentiableAt_id
  have he := mfderiv_comp z ((c.invAt hz).mdifferentiableAt (by simp)) d
  have dr := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  change HasFDerivAt r _ z at dr
  rw [mfderiv_eq_fderiv,dr.fderiv] at he
  exact DFunLike.congr_fun he a

omit [FiniteDimensional ℂ E] in
include ind in
theorem slice_omega {t : B} {z : E} (hz : (t,z) ∈ c.c.target) (a b : E) :
    omega c g (t,z) a b = plot Ω (slice c t) z ![a,b] := by
  rw [omega_eq c g hz,plot_eval,slice_back c hz,slice_back c hz]
  exact (ind.restricts _ (back c hz a) (back c hz b)).symm

include ind sm cl in
theorem moment_rate (F : B × E → E) (m : B → E → ℝ) (y : B × E) (hy : y ∈ c.c.target)
    (dF : ContDiffAt ℝ ∞ F y)
    (hol : DifferentiableAt ℂ (fun z => F (y.1,z)) y.2)
    (dm : ∀ z, (y.1,z) ∈ c.c.target → DifferentiableAt ℝ (m y.1) z ∧
      ∀ a, fderiv ℝ (m y.1) z a = omega c g (y.1,z) a (F (y.1,z))) :
    fderiv ℝ (logGram g c) y (0,F y) = -2 * realDiv (fderiv ℝ F y) := by
  let V := (fun z : E => (y.1,z)) ⁻¹' c.c.target
  have hV : IsOpen V := c.c.open_target.preimage (continuous_const.prodMk continuous_id)
  have hm : y.2 ∈ V := hy
  have hp : ContMDiffOn IE IX ∞ (slice c y.1) V :=
    fun _ h => (slice_smooth c h).contMDiffWithinAt
  obtain ⟨hw,hc⟩ := regularity_plot sm hV hp
  let R := fun z : E => (y.1,z)
  have dr : ContDiffAt ℝ ∞ R y.2 := contDiffAt_const.prodMk contDiffAt_id
  have dR := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  change HasFDerivAt R _ y.2 at dR
  have dd : ∀ᶠ z in 𝓝 y.2, DifferentiableAt ℝ (m y.1) z ∧
      ∀ a, fderiv ℝ (m y.1) z a = plot Ω (slice c y.1) z ![a,F (y.1,z)] := by
    filter_upwards [hV.eventually_mem hm] with z hz
    exact ⟨(dm z hz).1,fun a => ((dm z hz).2 a).trans (slice_omega c g ind hz _ _)⟩
  have dw (a b : E) : fderiv ℝ (fun p => omega c g p a b) y (0,F y) =
      -omega c g y (fderiv ℝ F y (0,a)) b - omega c g y a (fderiv ℝ F y (0,b)) := by
    have e := moment_transport ((dF.comp _ dr).of_le (by simp))
      ((hw.contDiffAt (hV.mem_nhds hm)).of_le (by simp)) (hc cl _ hm) dd a b
    have eq : (fun t => plot Ω (slice c y.1) t ![a,b]) =ᶠ[𝓝 y.2]
        (fun p => omega c g p a b) ∘ R :=
      (hV.eventually_mem hm).mono fun _ h => (slice_omega c g ind h a b).symm
    rw [eq.fderiv_eq,
      ← slice_omega c g ind (t := y.1) (z := y.2) hy,
      ← slice_omega c g ind (t := y.1) (z := y.2) hy] at e
    have d := ((omega_smooth c g hy a b).differentiableAt (by simp)).hasFDerivAt
    rw [(d.comp y.2 dR).fderiv,((dF.differentiableAt (by simp)).hasFDerivAt.comp y.2 dR).fderiv]
      at e
    exact e
  have h := vertical_read (dF.differentiableAt (by simp)) hol
  change _ = -2 * (DetMetric.detD E (verticalJet (fderiv ℝ F y))).re
  rw [verticalJet_eq h]
  apply log_deriv c g hy
  intro a b
  let K := fderiv ℂ (fun z => F (y.1,z)) y.2
  have dh := ((MetricChart.pairing_smooth c g hy a b).differentiableAt (by simp)).hasFDerivAt
  apply Complex.ext
  · have he := DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp y dh).fderiv (0,F y)
    rw [Complex.sub_re,Complex.neg_re]
    refine he.symm.trans ?_
    change fderiv ℝ (fun t => omega c g t a (Complex.I • b)) y (0,F y) =
      -omega c g y (K a) (Complex.I • b) - omega c g y a (Complex.I • K b)
    rw [dw,h,h]
    exact congrArg (fun z => -omega c g y (K a) (Complex.I • b) - omega c g y a z)
      (K.map_smul Complex.I b)
  · have he := DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp y dh).fderiv (0,F y)
    rw [Complex.sub_im,Complex.neg_im]
    refine he.symm.trans ?_
    change fderiv ℝ (fun t => omega c g t a b) y (0,F y) =
      -omega c g y (K a) b - omega c g y a (K b)
    rw [dw,h,h]

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
