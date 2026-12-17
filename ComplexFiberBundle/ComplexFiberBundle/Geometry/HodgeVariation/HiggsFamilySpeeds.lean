import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySard

noncomputable section
open Set Filter
open scoped Topology Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

variable {P : Parameter}

def ambient (b : P.Pts → Coord P.dim) (z : Coord P.dim) : Coord P.dim :=
  if h : z ∈ P.region then b ⟨z,h⟩ else 0

theorem ambient_eq (b : P.Pts → Coord P.dim) (x : P.Pts) :
    ambient (P := P) b x.val = b x := by
  simp only [ambient,dite_eq_left x.property]

theorem ambient_diff (hP : IsOpen P.region) {b : P.Pts → Coord P.dim}
    (hb : ∀ x, ParamAt P b x) (z : Coord P.dim) (hz : z ∈ P.region) :
    DifferentiableAt ℂ (ambient (P := P) b) z := by
  let x : P.Pts := ⟨z,hz⟩
  obtain ⟨g,hg,he⟩ := hb x
  apply (show DifferentiableAt ℂ g z from hg.self_of_nhds).congr_of_eventuallyEq
  have h' : Subtype.val '' {y : P.Pts | g y.val = b y} ∈ 𝓝 z :=
    hP.isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [h'] with y hy
  obtain ⟨a,ha,rfl⟩ := hy
  exact (ambient_eq (P := P) b a).trans ha.symm

/-- All target velocities at some point of any open subdomain are
realized by ordinary complex lines in the source, clipped off the germ. -/
theorem all_speeds_in_open (hP : IsOpen P.region) (b : P.Pts → Coord P.dim)
    (hb : ∀ x, ParamAt P b x) (W : Set (Coord P.dim))
    (hW : IsOpen W) (hn : W.Nonempty) (hi : W ⊆ range b) :
    ∃ x : P.Pts, b x ∈ W ∧ ∀ v : Coord P.dim,
      ∃ γ : ℂ → P.Pts, γ 0 = x ∧ DifferentiableAt ℂ (fun s => (γ s).val) 0 ∧
        HasDerivAt (fun s => b (γ s)) v 0 := by
  have him : W ⊆ (ambient (P := P) b) '' P.region := by
    intro y hy
    obtain ⟨x,rfl⟩ := hi hy
    exact ⟨x.val,x.property,ambient_eq (P := P) b x⟩
  obtain ⟨z,hz,hw,hs⟩ := regular_preimage (ambient_diff hP hb) hW hn him
  let x : P.Pts := ⟨z,hz⟩
  refine ⟨x,?_,?_⟩
  · rw [← ambient_eq (P := P) b x]
    exact hw
  intro v
  obtain ⟨u,rfl⟩ := hs v
  obtain ⟨γ,hγ,hd⟩ := linear_arc hP x u
  refine ⟨γ,hγ,hd.differentiableAt,?_⟩
  have hm : HasFDerivAt (ambient (P := P) b) (fderiv ℂ (ambient (P := P) b) z) (γ 0).val := by
    rw [hγ]
    exact (ambient_diff hP hb z hz).hasFDerivAt
  apply (hm.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => (ambient_eq (P := P) b (γ s)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
