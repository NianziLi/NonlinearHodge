import ComplexFiberBundle.Geometry.PeriodMaps.PathCech
import ComplexFiberBundle.Geometry.PeriodMaps.IntegralScalarExtensionForCurves

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]

open DirectImage
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {S C : Type} [TopologicalSpace S] [TopologicalSpace C]
  {f : X → S} {s : S} {U : Opens S}

set_option maxHeartbeats 2400000

abbrev locallyZ (f : X → S) := invCoeff f integerGerms PeriodMaps.integerCoordinates

/-- Restriction to the actual fiber, independent of any chosen chart. -/
def restrictZ (p : Products f) (hs : s ∈ U) (a : Code (locallyZ f) (preOpen p.cont U)) :
    Rep (CurveFiber f s) ℤ where
  rep x y := a.rep x.val y.val
  lift x _ := by
    have hx : x.val ∈ preOpen p.cont U := by
      change f x.val ∈ U
      rw [x.property]
      exact hs
    obtain ⟨b,hb⟩ := a.lift x.val hx
    refine ⟨fun y => b y.val,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hb] with y hy
    obtain ⟨c,hc⟩ := (invCoeff_integer_iff p.cont _ _).mp hy
    exact ⟨c,continuous_subtype_val.continuousAt.eventually hc⟩

def restrictClassZ (p : Products f) (hs : s ∈ U) :
    HOne (locallyZ f) (preOpen p.cont U) → One (CurveFiber f s) ℤ := by
  refine Quot.lift (fun a => clQ (restrictZ p hs a)) ?_
  rintro a b ⟨w,hw⟩
  apply (eq_classes _ _).mpr
  refine ⟨fun y => w y.val,fun x _ => ?_⟩
  have hx : x.val ∈ preOpen p.cont U := by
    change f x.val ∈ U
    rw [x.property]
    exact hs
  obtain ⟨c,hc⟩ := (invCoeff_integer_iff p.cont _ _).mp (hw x.val hx)
  exact ⟨c,continuous_subtype_val.continuousAt.eventually hc⟩

def traceZ (p : Products f) (s : S) : lattice p s → One (CurveFiber f s) ℤ := by
  refine Quot.lift (fun a : NeighborhoodClass p.cont (locallyZ f) s =>
    restrictClassZ p a.mem a.cls) ?_
  rintro a b ⟨i,hi⟩
  rw [← hi]
  generalize a.cls = c
  exact Quot.inductionOn c (fun _ => rfl)

def restrictRep (g : C(Y,X)) (a : Rep X A) : Rep Y A where
  rep x y := a.rep (g x) (g y)
  lift x _ := by
    obtain ⟨u,hu⟩ := a.lift (g x) trivial
    refine ⟨u ∘ g,?_⟩
    filter_upwards [g.continuous.continuousAt.eventually hu] with y hy
    obtain ⟨c,hc⟩ := hy
    exact ⟨c,g.continuous.continuousAt.eventually hc⟩

def restrictClass (g : C(Y,X)) : One X A → One Y A := by
  refine Quot.lift (fun a => clQ (restrictRep g a)) ?_
  rintro a b ⟨w,hw⟩
  apply (eq_classes _ _).mpr
  refine ⟨w ∘ g,fun x _ => ?_⟩
  obtain ⟨c,hc⟩ := hw (g x) trivial
  exact ⟨c,g.continuous.continuousAt.eventually hc⟩

theorem restrict_injective (g : Y ≃ₜ X) :
    Function.Injective (restrictClass (A := A) (cm g)) := by
  have h (u : One X A) : restrictClass (cm g.symm) (restrictClass (cm g) u) = u := by
    refine Quot.inductionOn u ?_
    intro a
    apply (eq_classes _ _).mpr
    refine ⟨0,fun x _ => ⟨0,Eventually.of_forall fun y => ?_⟩⟩
    change a.rep x y - a.rep (g (g.symm x)) (g (g.symm y)) - 0 = 0
    simp
  exact Function.LeftInverse.injective h

/-- The diagonal presentation in the product-stalk comparison uses
potentials uᵢ−uⱼ for a transition. The unrestricted resolution uses
wⱼ−wᵢ, hence the minus sign in this cochain. -/
def fromDiagonal (a : diagonalCocycles ℤ C ℤ) : Rep C ℤ where
  rep x y := -a.val (x,y)
  lift x _ := by
    refine ⟨fun z => -a.val (x,z),?_⟩
    filter_upwards [a.property.2 x] with y hy
    refine ⟨a.val (x,y),?_⟩
    filter_upwards [hy] with z hz
    change -a.val (y,z) - -a.val (x,z) = a.val (x,y)
    rw [hz]
    abel

theorem diagonal_separates [CompactSpace C] (a b : diagonalCocycles ℤ C ℤ)
    (e : clQ (fromDiagonal a) = clQ (fromDiagonal b)) :
    (diagonalBoundaries ℤ C ℤ).mkQ a = (diagonalBoundaries ℤ C ℤ).mkQ b := by
  obtain ⟨w,hw⟩ := (eq_classes _ _).mp e
  have h (x : C) : ∀ᶠ y in 𝓝 x, (a - b).val (x,y) = w y - w x := by
    obtain ⟨c,hc⟩ := hw x trivial
    have hdiag (d : diagonalCocycles ℤ C ℤ) : d.val (x,x) = 0 := by
      exact add_left_cancel (((d.property.2 x).self_of_nhds.self_of_nhds).symm.trans
        (add_zero _).symm)
    filter_upwards [hc] with y hy
    have he : -b.val (x,y) - -a.val (x,y) - w y = -b.val (x,x) - -a.val (x,x) - w x :=
      hy.trans hc.self_of_nhds.symm
    rw [hdiag,hdiag,neg_zero,sub_zero] at he
    change a.val (x,y) - b.val (x,y) = _
    calc
      _ = (-b.val (x,y) - -a.val (x,y) - w y) + w y := by abel
      _ = _ := by rw [he]; abel
  exact (Submodule.Quotient.eq _).mpr ⟨w,finite_range_of_diagonal_potential _ _ h,h⟩

local notation "zi" => PeriodMaps.integerCoordinates

/-- Restriction of a product presentation to the middle fiber. -/
theorem traceZ_chart (p : Products f) (q : ProductOne (p.C s) s integerGerms)
    (a : diagonalCocycles ℤ (p.C s) ℤ)
    (ha : (q.toFiber (integerGerms_local s)).Presents (zi s) a) :
    restrictClass (cm (p.chart s).fiber)
        (traceZ p s (chartsToStalk p integerGerms_local zi s (Quot.mk _ q))) =
      clQ (fromDiagonal a) := by
  let b := p.chart s
  let U := (hasFits b q).choose
  have hU : Fits b q U := (hasFits b q).choose_spec
  let r := back b s b.center
  let c := overFamily p.cont b zi q hU
  have hr (x : p.C s) : r x ∈ preOpen p.cont U := by
    change f (back b s b.center x) ∈ U
    rw [back_base b]
    exact hU.1
  let k (x : p.C s) : q.D.J := pick c (r x) (hr x)
  have hk (x : p.C s) : x ∈ interior (q.D.patch (k x)) :=
    (back_patch b p.cont _ _ _ x).mp (pick_mem c _ (hr x))
  obtain ⟨u,hu,he⟩ := ha
  have hv (i j : q.D.J) (y : p.C s) (hi : y ∈ interior (q.D.patch i))
      (hj : y ∈ interior (q.D.patch j)) :
      freeLift c j (r y) - freeLift c i (r y) = u i y - u j y := by
    have h := freeLift_diff c i j (r y) (hr y)
      ((back_patch b p.cont _ _ _ y).mpr hi) ((back_patch b p.cont _ _ _ y).mpr hj)
    have eg : ∀ᶠ t in 𝓝 s, u i y - u j y = q.val i j (t,y) :=
      Germ.coe_eq.mp (he i j y ⟨hi,hj⟩)
    exact h.trans ((put_back b (q.val i j) s b.center y).trans eg.self_of_nhds.symm)
  symm
  change clQ (fromDiagonal a) = clQ (restrictRep (cm b.fiber)
    (restrictZ p hU.1 (encode (invCoeff_germs f zi) c _ (freeLift_diff c))))
  apply (eq_classes _ _).mpr
  refine ⟨fun y => freeLift c (k y) (r y) + u (k y) y,fun x _ => ⟨-u (k x) x,?_⟩⟩
  filter_upwards [hu (k x) x (hk x),isOpen_interior.mem_nhds (hk x)] with y hy hy'
  change selected c (freeLift c) (r x) (r y) - -a.val (x,y) -
    (freeLift c (k y) (r y) + u (k y) y) = -u (k x) x
  rw [selected_on c _ (r x) (hr x),hy]
  have he' := hv (k x) (k y) y hy' (hk y)
  rw [sub_eq_iff_eq_add.mp he']
  change freeLift c (k x) (r y) - -(u (k x) y - u (k x) x) -
    (u (k x) y - u (k y) y + freeLift c (k x) (r y) + u (k y) y) = -u (k x) x
  abel

theorem traceZ_injective (p : Products f) (s : S) : Function.Injective (traceZ p s) := by
  have h (v : lattice p s) :
      ∃ a : diagonalCocycles ℤ (p.C s) ℤ,
        diagonalCoords p integerGerms_local zi s v = (diagonalBoundaries ℤ (p.C s) ℤ).mkQ a ∧
        restrictClass (cm (p.chart s).fiber) (traceZ p s v) = clQ (fromDiagonal a) := by
    obtain ⟨q,rfl⟩ := (chartsToStalk p integerGerms_local zi s).surjective v
    refine Quot.inductionOn q ?_
    intro q
    obtain ⟨a,ha⟩ := (q.toFiber (integerGerms_local s)).exists_presentation (zi s) ℤ
    refine ⟨a,?_,traceZ_chart p q a ha⟩
    rw [diagonalCoords,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact productCechComparison_mk _ _ _ _ ha
  intro v w e
  obtain ⟨a,hv,ha⟩ := h v
  obtain ⟨b,hw,hb⟩ := h w
  apply (diagonalCoords p integerGerms_local zi s).injective
  rw [hv,hw]
  exact diagonal_separates a b (by rw [← ha,← hb,e])

private theorem near_projection (p : Products f) (b : FamilyChart f s C)
    (x : ↥(f ⁻¹' b.U)) {P : C → Prop} (h : ∀ᶠ z in 𝓝 (b.chart x).2, P z) :
    ∀ᶠ y in 𝓝 x.val, ∃ hy : y ∈ f ⁻¹' b.U, P (b.chart ⟨y,hy⟩).2 := by
  rw [← (b.openSet.preimage p.cont).isOpenEmbedding_subtypeVal.map_nhds_eq x]
  apply eventually_map.mpr
  filter_upwards [b.chart.continuous.snd.continuousAt.eventually h] with y hy
  exact ⟨y.property,hy⟩

def extendZ (p : Products f) (b : FamilyChart f s C) (a : Rep C ℤ) :
    Code (locallyZ f) (preOpen p.cont ⟨b.U,b.openSet⟩) where
  rep x y := put b (fun i => put b (fun j => a.rep i.2 j.2) y) x
  lift x hx := by
    let i : ↥(f ⁻¹' b.U) := ⟨x,hx⟩
    obtain ⟨u,hu⟩ := a.lift (b.chart i).2 trivial
    refine ⟨put b (fun j => u j.2),?_⟩
    filter_upwards [near_projection p b i hu] with y hy
    obtain ⟨hy,c,hc⟩ := hy
    apply (invCoeff_integer_iff p.cont y _).mpr
    refine ⟨c,?_⟩
    filter_upwards [near_projection p b ⟨y,hy⟩ hc] with z hz
    obtain ⟨hz,e⟩ := hz
    rw [Pi.sub_apply]
    unfold put
    simp only [dite_eq_left (show f y ∈ b.U from hy),dite_eq_left (show f z ∈ b.U from hz)]
    exact e

theorem traceZ_surjective (p : Products f) (s : S) : Function.Surjective (traceZ p s) := by
  intro u
  refine Quot.inductionOn u ?_
  intro a
  let b := p.chart s
  let d := restrictRep (cm b.fiber) a
  let w : lattice p s := openGerm p.cont (locallyZ f) ⟨b.U,b.openSet⟩ (clQ (extendZ p b d)) b.center
  refine ⟨w,restrict_injective b.fiber ?_⟩
  change clQ (restrictRep (cm b.fiber) (restrictZ p b.center (extendZ p b d))) = clQ d
  apply (eq_classes _ _).mpr
  refine ⟨0,fun x _ => ⟨0,Eventually.of_forall fun y => ?_⟩⟩
  change d.rep x y - put b (fun i => put b (fun j => d.rep i.2 j.2)
    (back b s b.center y)) (back b s b.center x) - 0 = 0
  rw [put_back,put_back,sub_self,sub_zero]

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
