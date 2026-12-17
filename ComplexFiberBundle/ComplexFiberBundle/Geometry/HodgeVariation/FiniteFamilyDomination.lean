import ComplexFiberBundle.Geometry.HodgeVariation.FiniteOrbitExtension

noncomputable section
open Set Filter Topology
open scoped Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n m : ℕ} {V : Set (Coord n)} {f : Coord n → Coord n}
    {Γ : Type} [Group Γ] [Finite Γ] {a : Γ → Coord n → Coord n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

namespace OpenOrbit
variable (C : OpenOrbit V f a) {x : Coord n}

def split (m n : ℕ) : Coord (m+n) ≃L[ℂ] Coord m × Coord n :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Coord,Module.finrank_prod])

def prodMap (m : ℕ) (f : Coord n → Coord n) (z : Coord (m+n)) :=
  (split m n).symm ((split m n z).1,f (split m n z).2)

def prodDom (m : ℕ) (V : Set (Coord n)) :=
  (fun z => (split m n z).2) ⁻¹' V

theorem split_prodMap (m : ℕ) (f : Coord n → Coord n) (z : Coord (m+n)) :
    split m n (prodMap m f z) = ((split m n z).1,f (split m n z).2) :=
  (split m n).apply_symm_apply _

theorem prodMap_hol {z : Coord (m+n)} (h : DifferentiableAt ℂ f (split m n z).2) :
    DifferentiableAt ℂ (prodMap m f) z :=
  (split m n).symm.differentiableAt.comp z ((split m n).differentiableAt.fst.prodMk
    (h.comp z (split m n).differentiableAt.snd))

omit [Finite Γ] in
include C in
theorem prod_open (m : ℕ) (W : Set (Coord (m+n))) (h : W ⊆ prodDom m V)
    (hw : IsOpen W) : IsOpen (prodMap m f '' W) := by
  let e := split m n
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨A,B,hA,hB,ha,hb,hsub⟩ := isOpen_prod_iff.mp (e.toHomeomorph.isOpenMap W hw)
    (e z).1 (e z).2 (mem_image_of_mem e hz)
  have hi : B ⊆ V := by
    intro y hy
    obtain ⟨w,hw,hew⟩ := hsub (show ((e z).1,y) ∈ A ×ˢ B from ⟨ha,hy⟩)
    change e w = _ at hew
    have t : (e w).2 ∈ V := h hw
    rwa [hew] at t
  have hc : e (prodMap m f z) ∈ A ×ˢ (f '' B) := by
    rw [show e (prodMap m f z) = _ from split_prodMap m f z]
    exact ⟨ha,mem_image_of_mem f hb⟩
  filter_upwards [e.continuous.continuousAt ((hA.prod (C.open_map B hi hB)).mem_nhds hc)]
    with y hy
  obtain ⟨h₁,t,ht,h₂⟩ := hy
  obtain ⟨w,hw,hew⟩ := hsub (show ((e y).1,t) ∈ A ×ˢ B from ⟨h₁,ht⟩)
  change split m n w = _ at hew
  refine ⟨w,hw,e.injective ?_⟩
  change split m n _ = e y
  rw [split_prodMap,hew]
  exact Prod.ext rfl h₂

omit [Finite Γ] in
include C in
theorem product (m : ℕ) : OpenOrbit (prodDom m V) (prodMap m f)
    (fun g => prodMap m (a g)) := by
  let e := split m n
  refine ⟨C.op.preimage e.continuous.snd,C.prod_open m,fun z hz => prodMap_hol (C.hol _ hz),
    ?_,fun g z hz => prodMap_hol (C.act g _ hz),?_,?_,?_⟩
  · intro g z hz
    change (split m n (prodMap m (a g) z)).2 ∈ V
    rw [split_prodMap]
    exact C.mem _ _ hz
  · intro z hz
    apply (split m n).injective
    rw [split_prodMap,C.identity _ hz]
  · intro g k z hz
    apply (split m n).injective
    rw [split_prodMap,split_prodMap,split_prodMap,C.composition _ _ _ hz]
  · intro z hz w hw
    rw [← (split m n).injective.eq_iff,split_prodMap,split_prodMap,Prod.mk.injEq]
    constructor
    · rintro ⟨e₁,e₂⟩
      obtain ⟨g,hg⟩ := (C.orbits _ hz _ hw).mp e₂
      refine ⟨g,(split m n).injective ?_⟩
      rw [split_prodMap]
      exact Prod.ext e₁ hg
    · rintro ⟨g,hg⟩
      have eh := congrArg (split m n) hg
      rw [split_prodMap] at eh
      have e₁ := congrArg Prod.fst eh
      have e₂ := congrArg Prod.snd eh
      exact ⟨e₁,(C.orbits _ hz _ hw).mpr ⟨g,e₂⟩⟩

variable {P : Parameter} {W : Set (Coord P.dim)} {g : Coord P.dim → Coord n}

def graphSet (P : Parameter) (W : Set (Coord P.dim)) (V : Set (Coord n))
    (f : Coord n → Coord n) (g : Coord P.dim → Coord n) : Set (Coord (P.dim+n)) :=
  {z | (split P.dim n z).1 ∈ P.region ∩ W ∧
    (split P.dim n z).2 ∈ V ∧ f (split P.dim n z).2 = g (split P.dim n z).1}

omit [Finite Γ] in
include C in
theorem graph_analytic (hW : IsOpen W) (hg : ∀ t ∈ W, DifferentiableAt ℂ g t) :
    AnalyticLocus (graphSet P W V f g) := by
  let e := split P.dim n
  intro z hz
  obtain ⟨R,hR,hr,k,d,hd,he⟩ := P.region_analytic _ hz.1.1
  let U := e ⁻¹' ((R ∩ W) ×ˢ V)
  let j (w : Coord (P.dim+n)) := (split k n).symm (d (e w).1,f (e w).2 - g (e w).1)
  refine ⟨U,((hR.inter hW).prod C.op).preimage e.continuous,⟨⟨hr,hz.1.2⟩,hz.2.1⟩,
    k+n,j,?_,?_⟩
  · intro t ht
    have h₁ := (hd.differentiableAt (hR.mem_nhds ht.1.1)).comp t e.differentiableAt.fst
    have h₂ := ((C.hol _ ht.2).comp t e.differentiableAt.snd).sub
      ((hg _ ht.1.2).comp t e.differentiableAt.fst)
    exact ((split k n).symm.differentiableAt.comp t (h₁.prodMk h₂)).differentiableWithinAt
  · intro t ht
    unfold j
    rw [(split k n).symm.map_eq_zero_iff,Prod.mk_eq_zero,sub_eq_zero,
      ← he _ ht.1.1]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,ht.1.2⟩,ht.2,h.2⟩⟩
theorem ambient_event {P : Parameter} {x : P.Pts} {p : P.Pts → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ P.region, p ⟨y,hy⟩ := by
  have e : {z : P.Pts | p z} ∈ Filter.comap Subtype.val (𝓝 x.val) := by
    rw [← nhds_subtype]
    exact h
  obtain ⟨S,hS,hS'⟩ := Filter.mem_comap.mp e
  filter_upwards [hS] with y hy
  intro h'
  exact hS' (show (⟨y,h'⟩ : P.Pts) ∈ Subtype.val ⁻¹' S from hy)

include C in
/-- Descent through the reduced fiber product of a finite orbit family and an
arbitrary analytic parameter. The graph need not be smooth. -/
theorem parameter_descent_at (hW : IsOpen W) (hg : ∀ t ∈ W, DifferentiableAt ℂ g t)
    (F : P.Pts → Option E)
    (hF : ∀ (D : Parameter) (k : D.Pts → P.Pts) (l : D.Pts → (openParam V C.op).Pts),
      ParamHol D P k → ParamHol D (openParam V C.op) l →
      (∀ z, (k z).val ∈ W ∧ f (l z).val = g (k z).val) → PartialHol D (F ∘ k))
    {t : P.Pts} (ht : t.val ∈ W) (hx : x ∈ V) (he : f x = g t.val)
    {c : E} (hc : F t = some c) :
    ∃ G : Coord P.dim → E, (∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ G z) ∧
      ∀ᶠ y in 𝓝 t, F y = some (G y.val) := by
  let D : Parameter := ⟨P.dim+n,graphSet P W V f g,C.graph_analytic hW hg⟩
  let e := split P.dim n
  let k : D.Pts → P.Pts := fun z => ⟨(e z.val).1,z.property.1.1⟩
  let l : D.Pts → (openParam V C.op).Pts := fun z => ⟨(e z.val).2,z.property.2.1⟩
  have hk : ParamHol D P k := by
    refine ⟨(e.continuous.fst.comp continuous_subtype_val).subtype_mk _,fun z => ?_⟩
    exact ⟨fun y => (e y).1,Eventually.of_forall fun _ => e.differentiableAt.fst,
      Eventually.of_forall fun _ => rfl⟩
  have hl : ParamHol D (openParam V C.op) l := by
    refine ⟨(e.continuous.snd.comp continuous_subtype_val).subtype_mk _,fun z => ?_⟩
    exact ⟨fun y => (e y).2,Eventually.of_forall fun _ => e.differentiableAt.snd,
      Eventually.of_forall fun _ => rfl⟩
  let z₀ := e.symm (t.val,x)
  have e₀ : e z₀ = (t.val,x) := e.apply_symm_apply _
  have h₀ : z₀ ∈ D.region := by
    change (e z₀).1 ∈ P.region ∩ W ∧ (e z₀).2 ∈ V ∧ f (e z₀).2 = g (e z₀).1
    rw [e₀]
    exact ⟨⟨t.property,ht⟩,hx,he⟩
  let y₀ : D.Pts := ⟨z₀,h₀⟩
  have ek : k y₀ = t := by
    have h := congrArg Prod.fst e₀
    exact Subtype.ext h
  obtain ⟨H,hH,hEH⟩ := hF D k l hk hl (fun z => ⟨z.property.1.2,z.property.2.2⟩)
    y₀ c ((congrArg F ek).trans hc)
  let T := {z | (e z).1 ∈ P.region ∩ W ∧ (e z).2 = g (e z).1}
  let B (y : Coord P.dim) := if h : y ∈ P.region then F ⟨y,h⟩ else none
  let F' (z : Coord (P.dim+n)) := B (e z).1
  have eB (s : P.Pts) : B s.val = F s := by simp only [B,dite_eq_left s.property]
  have hz₀ : z₀ ∈ prodDom P.dim V := h₀.2.1
  have he' : ∀ᶠ z in 𝓝 z₀, prodMap P.dim f z ∈ T →
      F' (prodMap P.dim f z) = some (H z) := by
    filter_upwards [(C.product P.dim).op.mem_nhds hz₀,
      ambient_event (P := D) (x := y₀) hEH] with z hz hE
    intro hT
    have ep : e (prodMap P.dim f z) = ((e z).1,f (e z).2) := split_prodMap _ _ _
    change (e _).1 ∈ P.region ∩ W ∧ (e _).2 = g (e _).1 at hT
    rw [ep] at hT
    have hD : z ∈ D.region := ⟨hT.1,hz,hT.2⟩
    unfold F'
    rw [ep]
    exact (eB (k ⟨z,hD⟩)).trans (hE hD)
  obtain ⟨G,hG,eG⟩ := (C.product P.dim).extend_germ hz₀ hH he'
  let j (y : Coord P.dim) := e.symm (y,g y)
  have ej (y) : e (j y) = (y,g y) := e.apply_symm_apply _
  have ep₀ : prodMap P.dim f z₀ = j t.val := by
    apply e.injective
    rw [show e (prodMap P.dim f z₀) = ((e z₀).1,f (e z₀).2) from split_prodMap _ _ _,
      e₀,ej]
    exact Prod.ext rfl he
  rw [ep₀] at hG eG
  have hj (y) (hy : y ∈ W) : DifferentiableAt ℂ j y :=
    e.symm.differentiableAt.comp y (differentiableAt_id.prodMk (hg y hy))
  have hj₀ := (hj _ ht).continuousAt
  refine ⟨G ∘ j,?_,?_⟩
  · filter_upwards [hW.mem_nhds ht,hj₀.eventually hG] with y hy h'
    exact h'.comp _ (hj _ hy)
  · have hs : ∀ᶠ y in 𝓝 t.val, y ∈ W := hW.mem_nhds ht
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hs.and (hj₀.eventually eG))]
      with y hy
    have hT : j y.val ∈ T := by
      change (e (j y.val)).1 ∈ P.region ∩ W ∧ (e (j y.val)).2 = g (e (j y.val)).1
      rw [ej]
      exact ⟨⟨y.property,hy.1⟩,rfl⟩
    have h := hy.2 hT
    unfold F' at h
    rw [ej] at h
    exact (eB y).symm.trans h

end OpenOrbit

variable {X : Type*} {r : Plots X}

theorem chart_graph_descent (C : GeometricChart r) (hr : ParamStable r)
    (x : C.D.Pts) {n : ℕ} (O : OrbitChart r n) (hx : C.c x ∈ range O.w)
    {T : Parameter} {q : T.Pts → X} (F : T.Pts → Option E)
    (hF : ∀ D k, ParamHol D T k → r D (q ∘ k) → PartialHol D (F ∘ k))
    {W : Set (Coord T.dim)} (hW : IsOpen W)
    (j : Coord T.dim → Coord C.D.dim) (hj : ∀ u ∈ W, DifferentiableAt ℂ j u)
    (ej : ∀ t : T.Pts, t.val ∈ W → ∃ z : C.D.Pts, j t.val = z.val ∧ C.c z = q t)
    {t : T.Pts} (ht : t.val ∈ W) (ex : x.val = j t.val) {c : E} (hc : F t = some c) :
    ∃ G : Coord T.dim → E, (∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ G z) ∧
      ∀ᶠ y in 𝓝 t, F y = some (G y.val) := by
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
  obtain ⟨y,hy⟩ := hx
  let p : P.Pts := ⟨y.val,y,⟨x,hy.symm⟩,rfl⟩
  have hy' : pin Q A hA p = y := Subtype.ext rfl
  have he' : C.c (a p) = C.c x := (he p).trans ((congrArg O.w hy').trans hy)
  have hx' : f p.val = x.val :=
    (express_eq P b p).trans (congrArg Subtype.val (C.inj he'))
  refine H.parameter_descent_at hW hj F ?_ ht p.property (hx'.trans ex) hc
  intro D k l hk hl hg
  have hp : ParamHol P Q (pin Q A hA) := by
    refine ⟨continuous_subtype_val.subtype_mk _,fun z =>
      ⟨id,Eventually.of_forall fun _ => differentiableAt_id,Eventually.of_forall fun _ => rfl⟩⟩
  have eq : q ∘ k = fun t => O.w (pin Q A hA (l t)) := by
    funext t
    obtain ⟨z,hz,hz'⟩ := ej (k t) (hg t).1
    have hza : a (l t) = z := Subtype.ext
      ((express_eq P b (l t)).symm.trans ((hg t).2.trans hz))
    exact hz'.symm.trans ((congrArg C.c hza.symm).trans (he _))
  apply hF D k hk
  rw [eq]
  exact hr Q D O.w _ O.family (ParamHol.comp hp hl)

/-- Test a partial holomorphic function on any reduced parameter through all
changes on which a saturated map becomes an actual family. Each image point
must have both a geometric chart and a finite orbit family. -/
theorem dominated_descent (hr : ParamStable r) {T : Parameter} {q : T.Pts → X}
    (hq : Saturated r T q)
    (hG : ∀ t : T.Pts, ∃ C : GeometricChart r, q t ∈ range C.c)
    (hO : ∀ t : T.Pts, ∃ (n : ℕ) (O : OrbitChart r n), q t ∈ range O.w)
    (F : T.Pts → Option E)
    (hF : ∀ D k, ParamHol D T k → r D (q ∘ k) → PartialHol D (F ∘ k)) :
    PartialHol T F := by
  intro t c hc
  obtain ⟨C,hC⟩ := hG t
  obtain ⟨n,O,hO'⟩ := hO t
  let W := q ⁻¹' range C.c
  have hW : IsOpen W := saturated_preimage_open C.open_range hq
  let P := paramPart T W hW
  let y : P.Pts := ⟨t.val,t,hC,rfl⟩
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hq
  have hy : C.c (a y) = q t := he y
  have hz : C.c (a y) ∈ range O.w := hy.symm ▸ hO'
  obtain ⟨j,hj,ej⟩ := ha.2 y
  have h : ∀ᶠ s in 𝓝 t, ∃ z : C.D.Pts, j s.val = z.val ∧ C.c z = q s :=
    pin_eventually (hW := hW) (t := t) hC (ej.mono fun z h => ⟨a z,h,he z⟩)
  have hd : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ j z := hj
  obtain ⟨U,hU,ho,ht⟩ := mem_nhds_iff.mp (hd.and (OpenOrbit.ambient_event (P := T) h))
  exact chart_graph_descent C hr (a y) O hz F hF ho j (fun _ h => (hU h).1)
    (fun t h => (hU h).2 t.property) ht ej.self_of_nhds.symm hc

/-- A test of a new family can be made after arbitrary changes of parameter
on which the original plot is represented by an actual family. -/
theorem saturated_transfer {Y : Type*} {s : Plots Y} (hr : ParamStable r)
    {T : Parameter} {q : T.Pts → X} (hq : Saturated r T q)
    (hG : ∀ t : T.Pts, ∃ C : GeometricChart r, q t ∈ range C.c)
    (hO : ∀ t : T.Pts, ∃ (n : ℕ) (O : OrbitChart r n), q t ∈ range O.w)
    (p : T.Pts → Y)
    (hp : ∀ D k, ParamHol D T k → r D (q ∘ k) → s D (p ∘ k)) :
    Saturated s T p := by
  intro D k hk F nF sF dF u hu
  refine dominated_descent hr (Descent.stable r T D q k hq hk)
    (fun z => hG (k z)) (fun z => hO (k z)) (fun z => u z (p (k z))) ?_
  intro L l hl hr'
  have hkl := ParamHol.comp hk hl
  exact hu L l hl _ (hp L (k ∘ l) hkl hr')

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
end
