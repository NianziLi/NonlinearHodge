import NonlinearBKNMorphism.Geometry.Correspondence.AverageKahler
import Batteries.Tactic.OpenPrivate

/-!
# A suspended Kähler tensor from a closed positive (1,1)-form

With the convention that the tensor is complex linear in its second
argument, its real and imaginary parts are Ω(u,iv) and Ω(u,v).
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Coupling Coupling.Global ProjectiveMonodromy SuspendedMetric
open Bochner Graphs.Hamiltonian
open scoped Manifold Topology ContDiff
open private cyclic_of_closed from NonlinearBKNMorphism.Geometry.Correspondence.AverageKahler

universe u
attribute [local instance] realModel realTower realManifold
set_option maxHeartbeats 900000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) Ω)
    (hd : Subfibrations.ClosedTwo Ω)

local notation "V" => L.Y.model
local notation "Y" => L.Y.carrier
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

def tensorOfForm : Tensor L.Y where
  eval t := ⟨val Ω t.1 ![t.2.1,Complex.I • t.2.2],val Ω t.1 ![t.2.1,t.2.2]⟩

theorem tensorOfForm_im (y : Y) (u v : V) :
    ((tensorOfForm L Ω).eval (y,u,v)).im = val Ω y ![u,v] := rfl

include hΩ in
theorem form_positive : PositiveHermitian L.Y (tensorOfForm L Ω) where
  add y u v w := by
    let M := bilinear (val Ω y) u
    apply Complex.ext
    · change M (Complex.I • (v + w)) = M (Complex.I • v) + M (Complex.I • w)
      rw [smul_add,map_add]
    exact M.map_add _ _
  smul c y u v := by
    let M := bilinear (val Ω y) u
    have he (z : V) : M (c • z) = c.re * M z + c.im * M (Complex.I • z) := by
      have h : c • z = c.re • z + c.im • (Complex.I • z) := by
        rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
      rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply Complex.ext
    · change M (Complex.I • c • v) = c.re * M (Complex.I • v) - c.im * M v
      rw [smul_comm Complex.I c,he,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
      ring
    · change M (c • v) = c.re * M v + c.im * M (Complex.I • v)
      exact he _
  hermitian y u v := by
    apply Complex.ext
    · exact (baseMetric Ω hΩ).symm y u v
    exact swap_two (val Ω y) u v
  positive y u hu := hΩ.2.2 ⟨y,u⟩ hu

include hΩ hd in
private theorem form_plot {U : Set V} (ho : IsOpen U) {φ : V → Y}
    (hφ : MDifferentiableOn J J φ U) :
    ContDiffOn ℝ ∞ (plot Ω φ) U ∧
    (∀ x ∈ U, extDeriv (plot Ω φ) x = 0) ∧
    ∀ x ∈ U, ∀ u v, plot Ω φ x ![u,v] =
      (coefficient L.Y (tensorOfForm L Ω) φ u v x).im := by
  have hr : ContMDiffOn R R ∞ φ U :=
    Subfibrations.smoothOn_of_complex ho (Subfibrations.holomorphic_smoothOn ho hφ)
  obtain ⟨hs',hc'⟩ := smooth_closed_plot hΩ.1 hd ho hr
  refine ⟨hs',hc',?_⟩
  intro x hx u v
  have he (a : V) : D V V φ x a = (show V from mfderiv J J φ x a) :=
    Subfibrations.real_mfderiv_complex ((hφ x hx).mdifferentiableAt (ho.mem_nhds hx))
      ((hr.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)) a
  rw [plot_eval,he,he]
  rfl

include hΩ hd in
theorem form_kahler : Kahler L.Y (tensorOfForm L Ω) where
  toPositiveHermitian := form_positive L Ω hΩ
  smooth {O} ho φ hφ u v := by
    obtain ⟨hs,_,he⟩ := form_plot L Ω hΩ hd ho hφ
    let f (w : V) (x : V) := plot Ω φ x ![u,w]
    have hf (w : V) : ContDiffOn ℝ ∞ (fun x => (f w x : ℂ)) O :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousAlternatingMap.apply ℝ V ℝ ![u,w]).contDiff.comp_contDiffOn hs)
    apply ((hf (Complex.I • v)).add ((hf v).mul (contDiffOn_const (c := Complex.I)))).congr
    intro x hx
    have h : (coefficient L.Y (tensorOfForm L Ω) φ u (Complex.I • v) x).im =
        (coefficient L.Y (tensorOfForm L Ω) φ u v x).re := by
      let T : V →L[ℂ] V := mfderiv J J φ x
      change ((tensorOfForm L Ω).eval (φ x,T u,T (Complex.I • v))).im = _
      rw [map_smul,(form_positive L Ω hΩ).smul,Complex.I_mul_im]
      rfl
    unfold f
    rw [he x hx,he x hx,h]
    exact (Complex.re_add_im _).symm
  closed ho φ hφ x hx u v w := by
    obtain ⟨hs,hc,he⟩ := form_plot L Ω hΩ hd ho hφ
    have e (a b : V) :
        (fun z => (coefficient L.Y (tensorOfForm L Ω) φ a b z).im) =ᶠ[𝓝 x]
          fun z => plot Ω φ z ![a,b] :=
      (ho.eventually_mem hx).mono fun z hz => (he z hz a b).symm
    rw [(e v w).fderiv_eq,(e w u).fderiv_eq,(e u v).fderiv_eq]
    exact cyclic_of_closed ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
      (hc x hx) u v w

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
