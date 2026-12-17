import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitRestriction

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

variable {X : Type*} {r : Plots X} {n : ℕ}

variable (C : GeometricChart r) (O : OrbitChart r n)

theorem OrbitChart.dimension_eq (hr : ParamStable r)
    {x : C.D.Pts} (hx : C.c x ∈ range O.w) :
    n = C.D.dim := by
  let Q := openParam O.U O.op
  have hQ : IsOpen Q.region := O.op
  have hs := Descent.family_map hr Q O.w O.family
  let A := O.w ⁻¹' range C.c
  have hA : IsOpen A := saturated_preimage_open C.open_range hs
  let P := paramPart Q A hA
  have hP : IsOpen P.region := hQ.isOpenMap_subtype_val _ hA
  have hn : P.region.Nonempty := by
    obtain ⟨y,hy⟩ := hx
    exact ⟨y.val,y,⟨x,hy.symm⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hs
  let b := fun y : P.Pts => (a y).val
  let f := express P b
  have hf : ∀ z ∈ P.region, ContDiffAt ℝ 1 f z :=
    express_smooth P hP b ha.2
  have hfin (v : Coord C.D.dim) : {z ∈ P.region | f z = v}.Finite := by
    by_cases hv : v ∈ C.D.region
    · apply ((O.finite_fiber (C.c ⟨v,hv⟩)).image Subtype.val).subset
      rintro z ⟨hz,hz'⟩
      let p : P.Pts := ⟨z,hz⟩
      have hp : a p = ⟨v,hv⟩ := Subtype.ext ((express_eq P b p).symm.trans hz')
      refine ⟨pin Q A hA p,?_,rfl⟩
      exact (he p).symm.trans (congrArg C.c hp)
    · apply Set.finite_empty.subset
      rintro z ⟨hz,hz'⟩
      let p : P.Pts := ⟨z,hz⟩
      have hp : (a p).val = v := (express_eq P b p).symm.trans hz'
      exact (hv (hp ▸ (a p).property)).elim
  have ho (V : Set (Coord n)) (hi : V ⊆ P.region) (hV : IsOpen V) : IsOpen (f '' V) := by
    let B : Set Q.Pts := Subtype.val ⁻¹' V
    have hB : IsOpen B := hV.preimage continuous_subtype_val
    have hW := saturated_preimage_open (O.open_restriction B hB) C.saturated
    have him : f '' V = Subtype.val '' (C.c ⁻¹' (O.w '' B)) := by
      ext v
      constructor
      · rintro ⟨z,hz,rfl⟩
        let p : P.Pts := ⟨z,hi hz⟩
        exact ⟨a p,⟨pin Q A hA p,hz,(he p).symm⟩,(express_eq P b p).symm⟩
      · rintro ⟨y,⟨p,hp,hp'⟩,rfl⟩
        let t : P.Pts := ⟨p.val,hi hp⟩
        have ht : pin Q A hA t = p := Subtype.ext rfl
        have he' : C.c (a t) = C.c y := (he t).trans ((congrArg O.w ht).trans hp')
        exact ⟨p.val,hp,(express_eq P b t).trans (congrArg Subtype.val (C.inj he'))⟩
    rw [him]
    exact C.openD.isOpenMap_subtype_val _ hW
  have hdim : finrank ℝ (Coord n) = finrank ℝ (Coord C.D.dim) :=
    dimensions_of_finite_open hP hn hf hfin ho
  rw [← Module.finrank_mul_finrank ℝ ℂ (Coord n),
    ← Module.finrank_mul_finrank ℝ ℂ (Coord C.D.dim)] at hdim
  simp only [Coord,Module.finrank_pi,Complex.finrank_real_complex,Fintype.card_fin] at hdim
  omega

theorem OrbitChart.covered (hr : ParamStable r)
    {x : C.D.Pts} (hx : C.c x ∈ range O.w) :
    Covered C x := by
  have hd : n = C.D.dim := O.dimension_eq C hr hx
  subst n
  exact O.covers hx

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
