import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

variable {n : ℕ} {S W : Set (Coord n)} {f : Coord n → Coord n}

/-- A holomorphic map between equal dimensional open sets has a full
rank preimage somewhere over every open subset of its image. -/
theorem regular_preimage (hd : ∀ x ∈ S, DifferentiableAt ℂ f x)
    (hW : IsOpen W) (hn : W.Nonempty) (hi : W ⊆ f '' S) :
    ∃ x ∈ S, f x ∈ W ∧ Function.Surjective (fderiv ℂ f x) := by
  let D (x : Coord n) := (fderiv ℂ f x).restrictScalars ℝ
  let V := S ∩ f ⁻¹' W
  have hv : W ⊆ f '' V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hi hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have hD (x : Coord n) (hx : x ∈ V) : HasFDerivWithinAt f (D x) V x :=
    ((hd x hx.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  by_contra h
  have hdet (x : Coord n) (hx : x ∈ V) : (D x).det = 0 := by
    by_contra hz
    have hs := ((D x).toLinearMap.equivOfDetNeZero hz).surjective
    exact h ⟨x,hx.1,hx.2,hs⟩
  let μ : Measure (Coord n) := Measure.addHaar
  have hm : μ (f '' V) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hD hdet
  exact hW.measure_ne_zero μ hn (measure_mono_null hv hm)

def openParam (U : Set (Coord n)) (hU : IsOpen U) : Parameter where
  dim := n
  region := U
  region_analytic := by
    intro x hx
    refine ⟨U,hU,hx,1,fun _ => 0,by fun_prop,?_⟩
    intro z hz
    exact ⟨fun _ => rfl,fun _ => hz⟩

theorem linear_arc {Q : Parameter} (hQ : IsOpen Q.region)
    (x : Q.Pts) (v : Coord Q.dim) :
    ∃ γ : ℂ → Q.Pts, γ 0 = x ∧ HasDerivAt (fun s => (γ s).val) v 0 := by
  let a : ℂ → Coord Q.dim := fun s => x.val + s • v
  have he : a 0 = x.val := by simp [a]
  have hd : HasDerivAt a v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x.val
  have hi : a 0 ∈ Q.region := he.symm ▸ x.property
  let γ (s : ℂ) : Q.Pts := if h : a s ∈ Q.region then ⟨a s,h⟩ else x
  have hg : (fun s => (γ s).val) =ᶠ[𝓝 0] a := by
    filter_upwards [hd.continuousAt.eventually (hQ.mem_nhds hi)] with s hs
    simp only [γ,dite_eq_left (show a s ∈ Q.region from hs)]
  exact ⟨γ,Subtype.ext (hg.self_of_nhds.trans he),hd.congr_of_eventuallyEq hg⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
