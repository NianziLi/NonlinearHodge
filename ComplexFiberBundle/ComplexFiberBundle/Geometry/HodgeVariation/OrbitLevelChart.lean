import ComplexFiberBundle.Geometry.HodgeVariation.OrbitChartUnramified

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} {r : Plots X} {n : ℕ}

namespace OrbitChart

variable {Y : Type*} {s : Plots Y} {k m : ℕ} (O : OrbitChart r n)
    (p : (openParam O.U O.op).Pts)

theorem cut_level (hr : ParamStable r)
    (i : Y → X) (hi : Function.Injective i)
    (hs : ∀ (Q : Parameter) (f : Q.Pts → Y), s Q f ↔ r Q (i ∘ f))
    (fix : ∀ g, O.act g p = p)
    {P : Coord n → Coord m}
    (hp : ∀ᶠ x in 𝓝 p, O.w x ∈ range i ↔ P x.val = P p.val)
    {u : Coord k → Coord n} {v : Coord n → Coord k}
    (hu : u 0 = p.val) (hv : v p.val = 0)
    (au : AnalyticAt ℂ u 0) (av : AnalyticAt ℂ v p.val)
    (ru : ∀ᶠ z in 𝓝 0, v (u z) = z ∧ P (u z) = P p.val)
    (rv : ∀ᶠ x in 𝓝 p.val, P x = P p.val → u (v x) = x) :
    ∃ (F : OrbitChart s k) (p' : (openParam F.U F.op).Pts) (e : O.Γ ≃ F.Γ),
      p'.val = 0 ∧ i (F.w p') = O.w p ∧
      ∀ g, F.act (e g) p' = p' ∧
        ∀ᶠ z in 𝓝 0, u (F.actionMap (e g) z) = O.actionMap g (u z) := by
  let _ := O.grp
  let _ := O.finite
  let Q := openParam O.U O.op
  have hop : IsOpen Q.region := O.op
  obtain ⟨A,hA,oA,mA⟩ := mem_nhds_iff.mp (au.eventually_analyticAt.and ru)
  have hn : ∀ᶠ x in 𝓝 p.val, AnalyticAt ℂ v x ∧ v x ∈ A ∧
      (P x = P p.val → u (v x) = x) :=
    av.eventually_analyticAt.and ((av.continuousAt.eventually
      (oA.eventually_mem (show v p.val ∈ A by rwa [hv]))).and rv)
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp (hp.and
    ((continuous_subtype_val.continuousAt (x := p)).eventually hn))
  let B := {x : Q.Pts | ∀ g, O.act g x ∈ W}
  have oB : IsOpen B := isOpen_iff_mem_nhds.mpr fun x hx => eventually_all.mpr
    (fun g => (O.hol g).1.continuousAt (oW.mem_nhds (hx g)))
  have mB : p ∈ B := fun g => by rw [fix]; exact mW
  have sub (x) (hx : x ∈ B) : x ∈ W := by simpa only [O.identity] using hx 1
  have stable (g) (x) (hx : x ∈ B) : O.act g x ∈ B := by
    intro k
    rw [← O.composition]
    exact hx _
  let U := A ∩ u ⁻¹' (Subtype.val '' B)
  have oU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (oA.mem_nhds hz.1) ((hA hz.1).1.continuousAt
      ((hop.isOpenMap_subtype_val _ oB).mem_nhds hz.2))
  have mU : (0 : Coord k) ∈ U := ⟨mA,p,mB,hu.symm⟩
  let T := openParam U oU
  have hin (z : T.Pts) : u z.val ∈ Q.region := by
    obtain ⟨x,_,e⟩ := z.property.2
    exact e ▸ x.property
  let j : T.Pts → Q.Pts := fun z => ⟨u z.val,hin z⟩
  have hj (z : T.Pts) : j z ∈ B := by
    obtain ⟨x,hx,e⟩ := z.property.2
    exact (show x = j z from Subtype.ext e) ▸ hx
  have ej (z : T.Pts) : v (j z).val = z.val := (hA z.property.1).2.1
  have cj : ParamHol T Q j := by
    have hcu : ContinuousOn u U := fun _ h => (hA h.1).1.continuousAt.continuousWithinAt
    exact ⟨(continuousOn_iff_continuous_domRestrict.mp hcu).subtype_mk _,
      fun z => ⟨u,(oU.eventually_mem z.property).mono (fun _ h =>
        (hA h.1).1.differentiableAt),Eventually.of_forall (fun _ => rfl)⟩⟩
  have hw (z : T.Pts) : O.w (j z) ∈ range i :=
    (hW (sub _ (hj z))).1.mpr (hA z.property.1).2.2
  choose w he using hw
  have fw : s T w := by
    apply (hs T w).mpr
    rw [show i ∘ w = fun z => O.w (j z) from funext he]
    exact hr Q T O.w j O.family cj
  have back (x : Q.Pts) (hx : x ∈ B) (hx' : O.w x ∈ range i) :
      u (v x.val) = x.val ∧ v x.val ∈ U := by
    have h := hW (sub _ hx)
    have e := h.2.2.2 (h.1.mp hx')
    exact ⟨e,h.2.2.1,x,hx,e.symm⟩
  have ret (g) (z : T.Pts) := back (O.act g (j z)) (stable g _ (hj z))
    (by rw [← (O.orbits (j z) _).mpr ⟨g,rfl⟩]; exact ⟨w z,he z⟩)
  let a : O.Γ → T.Pts → T.Pts := fun g z => ⟨v (O.act g (j z)).val,(ret g z).2⟩
  have ja (g) (z : T.Pts) : j (a g z) = O.act g (j z) := Subtype.ext (ret g z).1
  have inj : Function.Injective j := fun z z' h =>
    Subtype.ext ((ej z).symm.trans ((congrArg (fun x : Q.Pts => v x.val) h).trans (ej z')))
  have hol (g) : ParamHol T T (a g) := by
    have h := ParamHol.comp (O.hol g) cj
    have dv (z : T.Pts) : AnalyticAt ℂ v (O.act g (j z)).val :=
      (hW (sub _ (stable g _ (hj z)))).2.1
    have hv' : Continuous (fun y : T.Pts => v (O.act g (j y)).val) := by
      refine continuous_iff_continuousAt.mpr (fun z => ?_)
      exact (dv z).continuousAt.comp (f := fun y : T.Pts => (O.act g (j y)).val)
        (continuous_subtype_val.comp h.1).continuousAt
    refine ⟨hv'.subtype_mk _,fun z => ?_⟩
    · obtain ⟨f,hf,ef⟩ := h.2 z
      have e : f z.val = (O.act g (j z)).val := ef.self_of_nhds
      have hv' : AnalyticAt ℂ v (f z.val) := e.symm ▸ dv z
      refine ⟨v ∘ f,?_,ef.mono (fun _ h => congrArg v h)⟩
      filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually hv'.eventually_analyticAt]
        with x hx hr using hr.differentiableAt.comp x hx
  have orb (z t : T.Pts) : w z = w t ↔ ∃ g, a g z = t := by
    rw [← hi.eq_iff,he,he,O.orbits]
    exact exists_congr fun g => by rw [← ja,inj.eq_iff]
  have hq (V : Set Y) (hV : V ⊆ range w) : PlotOpen s V ↔ IsOpen (w ⁻¹' V) := by
    refine ⟨fun h => h T w fw,fun hopV => ?_⟩
    let R := Subtype.val '' (w ⁻¹' V)
    have oR : IsOpen R := oU.isOpenMap_subtype_val _ hopV
    let J : Set Q.Pts := B ∩ {x | v x.val ∈ R}
    have oJ : IsOpen J := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have dv := (hW (sub _ hx.1)).2.1.continuousAt
      exact inter_mem (oB.mem_nhds hx.1)
        ((continuous_subtype_val (p := fun z => z ∈ Q.region)).continuousAt (x := x) (dv (oR.mem_nhds hx.2)))
    have hset : V = i ⁻¹' (O.w '' J) := by
      ext y
      constructor
      · intro hy
        obtain ⟨z,rfl⟩ := hV hy
        exact ⟨j z,⟨hj z,z,hy,(ej z).symm⟩,(he z).symm⟩
      · rintro ⟨x,⟨hx,hv'⟩,hx'⟩
        have e := (back x hx ⟨y,hx'.symm⟩).1
        obtain ⟨z,hz,hvz⟩ := hv'
        have hjz : j z = x := Subtype.ext ((congrArg u hvz).trans e)
        have hy : w z = y := hi ((he z).trans ((congrArg O.w hjz).trans hx'))
        exact hy ▸ (show w z ∈ V from hz)
    rw [hset]
    exact fun D q h => O.open_restriction J oJ D (i ∘ q) ((hs D q).mp h)
  let F : OrbitChart s k := ⟨U,oU,w,fw,O.Γ,O.grp,O.finite,a,
    fun z => inj ((ja 1 z).trans (O.identity _)),fun g h z => inj (by
      rw [ja,ja,ja,O.composition]),hol,orb,hq⟩
  let p' : T.Pts := ⟨0,mU⟩
  have hj₀ : j p' = p := Subtype.ext hu
  refine ⟨F,p',Equiv.refl _,rfl,(he p').trans (congrArg O.w hj₀),fun g => ⟨?_,?_⟩⟩
  · apply inj
    change j (a g p') = j p'
    rw [ja,hj₀,fix]
  · filter_upwards [oU.mem_nhds mU] with z hz
    let y : T.Pts := ⟨z,hz⟩
    change u (F.actionMap g y.val) = O.actionMap g (j y).val
    rw [F.actionMap_apply,O.actionMap_apply]
    exact congrArg Subtype.val (ja g y)

end OrbitChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
