import NonlinearBKNMorphism.Algebra.LieTheory.OperatorChartTopology
import Mathlib.Topology.Homotopy.Lifting

/-!
Li–Sheng, Associated bundles, Definition 2.34, source line 1051.
Lift multiplication and inversion through the universal covering, based at
a chosen point of its total space. Uniqueness of lifts proves the group
laws. A sheet carries the original holomorphic matrix coordinates.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.Suspension
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u

private theorem recordCover {H Y : Type u} [TopologicalSpace H]
    (t : TopologicalSpace Y) (p : Y → H) (hp : IsCoveringMap p) (hs : SimplyConnectedSpace Y) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (q : X → H),
      IsCoveringMap q ∧ SimplyConnectedSpace X := ⟨Y,t,p,hp,hs⟩

private theorem obtainCover {H : Type u} [TopologicalSpace H]
    (pc : PathConnectedSpace H) (lc : LocallyPathConnectedSpace H)
    (balls : ∀ x : H, ∃ U : Set H, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (q : X → H),
      IsCoveringMap q ∧ SimplyConnectedSpace X := by
  have universal : UniversalCoverExistence H := by
    apply ComplexFiberBundle.Geometry.FlatBundles.PathCover.universal
  obtain ⟨C⟩ := universal pc lc balls
  cases C
  apply recordCover <;> assumption

private theorem basedLift {H Y A : Type u} [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : Y → H} (hp : IsCoveringMap p) (f : C(A,H)) (a : A) (y : Y) (h : p y = f a) :
    ∃! l : C(A,Y), p ∘ l = f ∧ l a = y := by
  simpa only [funext_iff, Function.comp_apply, and_comm] using
    hp.existsUnique_continuousMap_lifts f a y h

private theorem simplyProduct {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  first
  | infer_instance
  | apply simply_connected_iff_paths_homotopic'.mpr
    refine ⟨inferInstance,?_⟩
    intro a b p q
    have h₁ : (p.map continuous_fst).Homotopic (q.map continuous_fst) := by
      apply (simply_connected_iff_paths_homotopic'.mp (inferInstance : SimplyConnectedSpace X)).2
    have h₂ : (p.map continuous_snd).Homotopic (q.map continuous_snd) := by
      apply (simply_connected_iff_paths_homotopic'.mp (inferInstance : SimplyConnectedSpace Y)).2
    obtain ⟨F⟩ := h₁
    obtain ⟨G⟩ := h₂
    refine ⟨{ toFun := fun z => (F z,G z)
              continuous_toFun := F.continuous.prodMk G.continuous
              map_zero_left := fun t => Prod.ext (F.apply_zero t) (G.apply_zero t)
              map_one_left := fun t => Prod.ext (F.apply_one t) (G.apply_one t)
              prop' := ?_ }⟩
    intro t s hs
    exact Prod.ext (F.prop' t s hs) (G.prop' t s hs)

private theorem liftGroup {H Y : Type u} [TopologicalSpace H] [Group H]
    [IsTopologicalGroup H] [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : Y → H) (hp : IsCoveringMap p) (e : Y) :
    ∃ g : Group Y,
      letI := g
      (1 : Y) = e ∧ IsTopologicalGroup Y ∧
        ∃ q : Y →* H, ∀ x, q x = (p e)⁻¹ * p x := by
  letI : SimplyConnectedSpace (Y × Y) := simplyProduct
  letI : SimplyConnectedSpace (Y × Y × Y) := simplyProduct
  let k := fun x => (p e)⁻¹ * p x
  have ck : Continuous k := continuous_const.mul hp.continuous
  have ke : k e = 1 := inv_mul_cancel _
  let f : C(Y × Y,H) := ⟨fun z => p e * (k z.1 * k z.2),
    continuous_const.mul ((ck.comp continuous_fst).mul (ck.comp continuous_snd))⟩
  have fe : p e = f (e,e) := by
    change p e = p e * (k e * k e)
    rw [ke,one_mul,mul_one]
  obtain ⟨m,⟨hm,me⟩,_⟩ := basedLift hp f (e,e) e fe
  let j : C(Y,H) := ⟨fun x => p e * (k x)⁻¹,continuous_const.mul ck.inv⟩
  have je : p e = j e := by
    change p e = p e * (k e)⁻¹
    rw [ke,inv_one,mul_one]
  obtain ⟨i,⟨hi,ie⟩,_⟩ := basedLift hp j e e je
  have km (x y : Y) : k (m (x,y)) = k x * k y := by
    have h : p (m (x,y)) = p e * (k x * k y) := congrFun hm (x,y)
    change (p e)⁻¹ * p (m (x,y)) = _
    rw [h,inv_mul_cancel_left]
  have ki (x : Y) : k (i x) = (k x)⁻¹ := by
    have h : p (i x) = p e * (k x)⁻¹ := congrFun hi x
    change (p e)⁻¹ * p (i x) = _
    rw [h,inv_mul_cancel_left]
  have unique {A : Type u} [TopologicalSpace A] [SimplyConnectedSpace A]
      [LocallyPathConnectedSpace A] (a : A) (u v : A → Y)
      (cu : Continuous u) (cv : Continuous v) (ha : u a = v a)
      (he : ∀ z, k (u z) = k (v z)) : u = v := by
    let w : C(A,H) := ⟨p ∘ u,hp.continuous.comp cu⟩
    obtain ⟨l,_,hl⟩ := basedLift hp w a (u a) rfl
    have h₁ : (⟨u,cu⟩ : C(A,Y)) = l := hl _ ⟨rfl,rfl⟩
    have h₂ : (⟨v,cv⟩ : C(A,Y)) = l := by
      apply hl
      refine ⟨?_,ha.symm⟩
      funext z
      have h : (p e)⁻¹ * p (u z) = (p e)⁻¹ * p (v z) := he z
      exact (mul_left_cancel h).symm
    exact funext fun z => DFunLike.congr_fun (h₁.trans h₂.symm) z
  have left : ∀ x, m (e,x) = x := by
    have h := unique e (fun x => m (e,x)) id
      (m.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id me
      (fun x => by simpa only [id,ke,one_mul] using km e x)
    exact fun x => congrFun h x
  have right : ∀ x, m (x,e) = x := by
    have h := unique e (fun x => m (x,e)) id
      (m.continuous.comp (continuous_id.prodMk continuous_const)) continuous_id me
      (fun x => by simpa only [id,ke,mul_one] using km x e)
    exact fun x => congrFun h x
  have inv : ∀ x, m (i x,x) = e := by
    have h := unique e (fun x => m (i x,x)) (fun _ => e)
      (m.continuous.comp (i.continuous.prodMk continuous_id)) continuous_const
      (by
        change m (i e,e) = e
        rw [ie,me]) (fun x => by
        change k (m (i x,x)) = k e
        rw [km,ki,inv_mul_cancel,ke])
    exact fun x => congrFun h x
  have assoc : ∀ x y z, m (m (x,y),z) = m (x,m (y,z)) := by
    let u := fun z : Y × Y × Y => m (m (z.1,z.2.1),z.2.2)
    let v := fun z : Y × Y × Y => m (z.1,m (z.2.1,z.2.2))
    have cu : Continuous u := m.continuous.comp
      ((m.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
    have cv : Continuous v := m.continuous.comp
      (continuous_fst.prodMk (m.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd)))
    have h := unique (e,e,e) u v cu cv
      (by change m (m (e,e),e) = m (e,m (e,e)); rw [me])
      (by intro z; simp only [u,v,km,mul_assoc])
    exact fun x y z => congrFun h (x,y,z)
  letI : Group Y := {
    one := e
    mul := fun x y => m (x,y)
    inv := i
    mul_assoc := assoc
    one_mul := left
    mul_one := right
    inv_mul_cancel := inv }
  let q : Y →* H := { toFun := k, map_one' := ke, map_mul' := km }
  exact ⟨inferInstance,rfl,{ continuous_mul := m.continuous, continuous_inv := i.continuous },
    q,fun _ => rfl⟩

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [PathConnectedSpace H]

/-- Lift the group and its operator coordinates to the simply connected cover. -/
theorem liftOperatorChart {B : E →L[ℂ] COp E} {P : COp E →L[ℂ] E}
    (C : OperatorChart B P H) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : Group Y),
      IsTopologicalGroup Y ∧ SimplyConnectedSpace Y ∧ Nonempty (OperatorChart B P Y) := by
  have charts (x : H) : ∃ c : OpenPartialHomeomorph H E, x ∈ c.source :=
    ⟨leftChart C.chart x,leftChartMem C.chart C.mem x⟩
  obtain ⟨lc,balls⟩ := chartLocalTopology charts
  obtain ⟨Y,t,p,hp,sc⟩ := obtainCover (inferInstance : PathConnectedSpace H) lc balls
  letI : TopologicalSpace Y := t
  letI : SimplyConnectedSpace Y := sc
  have yc (y : Y) : ∃ c : OpenPartialHomeomorph Y E, y ∈ c.source := by
    obtain ⟨d,hd,_⟩ := hp.isLocalHomeomorph y
    exact ⟨d.trans (leftChart C.chart (d y)),hd,leftChartMem C.chart C.mem (d y)⟩
  letI : LocallyPathConnectedSpace Y := (chartLocalTopology yc).1
  obtain ⟨e⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g,one,tg,q,hq⟩ := liftGroup p hp e
  letI : Group Y := g
  letI : IsTopologicalGroup Y := tg
  subst e
  obtain ⟨d,hd,hdp⟩ := hp.isLocalHomeomorph (1 : Y)
  have eq (y : Y) (hy : y ∈ d.source) : d y = p y := by
    first
    | exact congrFun hdp y
    | exact (congrFun hdp y).symm
    | exact hdp hy
    | exact (hdp hy).symm
  let c := d.trans (leftChart C.chart (p 1))
  have h1 : (1 : Y) ∈ c.source := by
    refine ⟨hd,?_⟩
    change d 1 ∈ (leftChart C.chart (p 1)).source
    rw [eq _ hd]
    exact leftChartMem C.chart C.mem _
  have project (z : E) (hz : z ∈ c.target) : q (c.symm z) = C.chart.symm z := by
    have h : p 1 * C.chart.symm z ∈ d.target := hz.2
    rw [hq]
    change (p 1)⁻¹ * p (d.symm (p 1 * C.chart.symm z)) = _
    rw [← eq _ (d.map_target h),d.right_inv h,inv_mul_cancel_left]
  refine ⟨Y,t,g,tg,sc,⟨?_⟩⟩
  refine {
    rep := C.rep.comp q
    chart := c
    mem := h1
    read := ?_
    u := C.u
    v := C.v
    deriv := C.deriv
    write := ?_ }
  · intro y hy
    have mem : (p 1)⁻¹ * d y ∈ C.chart.source := hy.2.2
    change C.chart ((p 1)⁻¹ * d y) = P (C.rep (q y) - 1)
    rw [C.read _ mem,eq y hy.1,hq]
  · intro z hz
    obtain ⟨u,v,h,h'⟩ := C.write z hz.1.1
    refine ⟨u,v,?_,?_⟩
    · change C.rep (q (c.symm z)) = _
      rw [project z hz,h]
    · change C.rep (q ((c.symm z)⁻¹)) = _
      rw [map_inv,project z hz,h']

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
