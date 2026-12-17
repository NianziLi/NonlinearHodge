import ComplexFiberBundle.Geometry.HodgeVariation.PlotPartialOrbit
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {X : Type*} {r : Plots X}

/-- Near any common point, pass from an open family with finite holomorphic
orbits to a coarse chart. The transition has no required local section. -/
theorem chart_descent_at (C : GeometricChart r) (hr : ParamStable r) (F : X → Option ℂ)
    (hF : ∀ P : Parameter, IsOpen P.region → ∀ q : P.Pts → X, r P q → PartialHol P (F ∘ q))
    (x : C.D.Pts) {n : ℕ} (O : OrbitChart r n) (hx : C.c x ∈ range O.w) :
    LocalHol (ambient C.D (F ∘ C.c)) x.val := by
  have hd := O.dimension_eq C hr hx
  subst n
  let _ := O.grp
  let _ := O.finite
  let Q := openParam O.U O.op
  have hQ : IsOpen Q.region := O.op
  have hs := Descent.family_map hr Q O.w O.family
  let A := O.w ⁻¹' range C.c
  have hA : IsOpen A := saturated_preimage_open C.open_range hs
  let P := paramPart Q A hA
  have hP : IsOpen P.region := hQ.isOpenMap_subtype_val _ hA
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hs
  let b := fun y : P.Pts => (a y).val
  let f := express P b
  let u := fun g : O.Γ => express Q (fun p => (O.act g p).val)
  have ho (V : Set (Coord C.D.dim)) (hi : V ⊆ P.region) (hV : IsOpen V) :
      IsOpen (f '' V) := by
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
  have hu (g : O.Γ) (p : Q.Pts) : u g p.val = (O.act g p).val :=
    express_eq Q _ p
  have hq (z : Coord C.D.dim) (hz : z ∈ P.region) : z ∈ Q.region :=
    (pin Q A hA ⟨z,hz⟩).property
  have H : OpenOrbit P.region f u := by
    refine ⟨hP,ho,express_hol P hP b ha.2,?_,?_,?_,?_,?_⟩
    · intro g z hz
      let p : P.Pts := ⟨z,hz⟩
      let y := pin Q A hA p
      have hw : O.w y = O.w (O.act g y) := (O.orbits _ _).mpr ⟨g,rfl⟩
      exact ⟨O.act g y,⟨a p,(he p).trans hw⟩,(hu g y).symm⟩
    · intro g z hz
      exact express_hol Q hQ _ (O.hol g).2 z (hq z hz)
    · intro z hz
      let y : Q.Pts := ⟨z,hq z hz⟩
      exact (hu 1 y).trans (congrArg Subtype.val (O.identity y))
    · intro g h z hz
      let y : Q.Pts := ⟨z,hq z hz⟩
      change u (g * h) y.val = u g (u h y.val)
      rw [hu,hu,O.composition,hu]
    · intro z hz t ht
      let p : P.Pts := ⟨z,hz⟩
      let q : P.Pts := ⟨t,ht⟩
      let y := pin Q A hA p
      let v := pin Q A hA q
      have hz' : f z = (a p).val := express_eq P b p
      have ht' : f t = (a q).val := express_eq P b q
      have hf : f z = f t ↔ O.w y = O.w v := by
        rw [hz',ht',show O.w y = C.c (a p) from (he p).symm,
          show O.w v = C.c (a q) from (he q).symm]
        exact ⟨fun h => congrArg C.c (Subtype.ext h),fun h => congrArg Subtype.val (C.inj h)⟩
      refine hf.trans ((O.orbits y v).trans ?_)
      exact ⟨fun ⟨g,hg⟩ => ⟨g,(hu g y).trans (congrArg Subtype.val hg)⟩,
        fun ⟨g,hg⟩ => ⟨g,Subtype.ext ((hu g y).symm.trans hg)⟩⟩
  let G := ambient C.D (F ∘ C.c)
  have hg (p : P.Pts) : G (f p.val) = F (O.w (pin Q A hA p)) := by
    rw [show f p.val = (a p).val from express_eq P b p]
    exact (ambient_eq C.D (F ∘ C.c) (a p)).trans (congrArg F (he p))
  obtain ⟨y,hy⟩ := hx
  let p : P.Pts := ⟨y.val,y,⟨x,hy.symm⟩,rfl⟩
  have hy' : pin Q A hA p = y := Subtype.ext rfl
  have he' : C.c (a p) = C.c x := (he p).trans ((congrArg O.w hy').trans hy)
  have hx' : f p.val = x.val :=
    (express_eq P b p).trans (congrArg Subtype.val (C.inj he'))
  rw [← hx']
  exact H.partial_descent p.property G
    (ambient_hol Q hQ (F ∘ O.w) (hF Q hQ _ O.family) A hA (G ∘ f) hg)

/-- Open-parameter classification tests suffice in coarse coordinates
on the locus covered by actual finite orbit families. -/
theorem chart_descent (C : GeometricChart r) (hr : ParamStable r) (F : X → Option ℂ)
    (hF : ∀ P : Parameter, IsOpen P.region → ∀ q : P.Pts → X, r P q → PartialHol P (F ∘ q))
    (hO : ∀ x : C.D.Pts, ∃ (n : ℕ) (O : OrbitChart r n), C.c x ∈ range O.w) :
    PartialHol C.D (F ∘ C.c) := by
  intro x c hc
  obtain ⟨n,O,hx⟩ := hO x
  obtain ⟨g,hg,he⟩ := chart_descent_at C hr F hF x O hx c
    ((ambient_eq C.D (F ∘ C.c) x).trans hc)
  refine ⟨g,hg,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
  exact (ambient_eq C.D (F ∘ C.c) y).symm.trans hy

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
