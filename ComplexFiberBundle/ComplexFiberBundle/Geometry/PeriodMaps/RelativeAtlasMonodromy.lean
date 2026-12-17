import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHorizontalAtlases

/-! Holomorphicity of monodromy for open horizontal atlases on a marked
product. All neighborhoods here are neighborhoods in the total space. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

def FrameCover.slice (A : FrameCover (E × X)) (t : E) : FrameCover X :=
  A.comap (fun x => (t,x)) (continuous_const.prodMk continuous_id)

def presents (A : FrameCover (E × X)) (P : E → DeRham X) (B : Set E) : Prop :=
  ∀ t ∈ B, ∃ L : FramedLine X, line L = P t ∧ (A.slice t).carries L

namespace FrameCover

variable (A : FrameCover (E × X)) {P : E → DeRham X} {B : Set E}

theorem constant_relative (h : A.absoluteOn (Prod.fst ⁻¹' B)) :
    A.relativeOn Prod.fst B := by
  intro i j y hy hi hj
  exact ⟨fun _ => A.weight i y - A.weight j y,differentiableAt_const _,h i j y hy hi hj⟩

/-- Even if the center of a horizontal frame is over a different
parameter, its restriction computes the same transport. -/
theorem all_charts (a : A.relativeOn Prod.fst B)
    (r : presents A P B) (t : E) (ht : t ∈ B) :
    ∃ L : FramedLine X, line L = P t ∧
      ∀ i (p : C(I,X)), (∀ s, (t,p s) ∈ A.U i) →
        L (pathClass p) = A.weight i (t,p 1) - A.weight i (t,p 0) := by
  let g : X → E × X := fun y => (t,y)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  let U := fun i => g ⁻¹' A.U i
  let W := fun i y => A.weight i (g y)
  have h : CompatiblePotentials U W := by
    intro i j y hi hj
    obtain ⟨u,_,hu⟩ := a i j (g y) ht hi hj
    filter_upwards [(hg.tendsto y).eventually hu] with z hz
    have he : W i z - W j z = W i y - W j y := hz.trans hu.self_of_nhds.symm
    calc
      _ = (W i z - W j z) - (W i y - W j y) + (W j z - W j y) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  obtain ⟨L,hL⟩ := exists_descendPotentials U (fun i => (A.openU _).preimage hg)
    (fun x => ⟨g x,A.mem (g x)⟩) W h
  obtain ⟨M,hm,hm'⟩ := r t ht
  have hL' : (A.slice t).carries L := fun i p hp => hL (g i) p hp
  exact ⟨L,(congrArg line (hL'.unique hm')).trans hm,hL⟩

/-- Modulo any additive subgroup of admissible scalar germs, a path
transport telescopes to point bases. Its restriction to cycles vanishes. -/
private theorem regular (a : A.relativeOn Prod.fst B)
    (r : presents A P B) (x : E) (hx : B ∈ 𝓝 x)
    (H : AddSubgroup (E → UnitsA))
    (congr : ∀ {f g : E → UnitsA}, f =ᶠ[𝓝 x] g → g ∈ H → f ∈ H)
    (tr : ∀ i j y, (x,y) ∈ A.U i → (x,y) ∈ A.U j →
      (fun t => A.weight i (t,y) - A.weight j (t,y)) ∈ H)
    (z : IntegralH1 X) :
    (fun t => monodromy (P t) z) ∈ H := by
  classical
  have ex (t : E) : ∃ L : FramedLine X, t ∈ B →
      line L = P t ∧ ∀ i (p : C(I,X)), (∀ s, (t,p s) ∈ A.U i) →
        L (pathClass p) = A.weight i (t,p 1) - A.weight i (t,p 0) := by
    by_cases h : t ∈ B
    · obtain ⟨L,hL⟩ := A.all_charts a r t h
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun ht => (h ht).elim⟩
  choose L hL using ex
  let R : PathQuotient X →+ (E → UnitsA) := {
    toFun := fun z t => L t z
    map_zero' := funext fun t => map_zero (L t)
    map_add' := fun i j => funext fun t => map_add (L t) i j }
  let q := QuotientAddGroup.mk' H
  let W (i : E × X) (y : X) (t : E) := A.weight i (t,y)
  let v (y : X) := q (W (x,y) y)
  have hv (i : E × X) (y : X) (hy : (x,y) ∈ A.U i) : q (W i y) = v y := by
    change q (W i y) = q (W (x,y) y)
    rw [← sub_eq_zero,← map_sub q]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (tr _ _ y hy (A.mem _))
  have he (p : C(I,X)) : (q.comp R) (pathClass p) = v (p 1) - v (p 0) := by
    refine endpoint_formula_of_local (q.comp R) v ?_ p
    intro y
    let i := (x,y)
    obtain ⟨T,hT,U,hU,hTU⟩ := mem_nhds_prod_iff.mp ((A.openU i).mem_nhds (A.mem i))
    refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,?_⟩
    intro p hp
    have inU (t : E) (ht : t ∈ T) (s : I) : (t,p s) ∈ A.U i :=
      hTU ⟨ht,interior_subset (hp s)⟩
    have hq : q (R (pathClass p)) = q (W i (p 1) - W i (p 0)) := by
      rw [← sub_eq_zero,← map_sub q]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine congr (g := 0) ?_ H.zero_mem
      filter_upwards [hx,hT] with t ht hT'
      change L t (pathClass p) - (A.weight i (t,p 1) - A.weight i (t,p 0)) = 0
      exact sub_eq_zero.mpr ((hL t ht).2 i p (inU t hT'))
    rw [AddMonoidHom.comp_apply,hq,map_sub,hv _ _ (inU x (mem_of_mem_nhds hT) 1),
      hv _ _ (inU x (mem_of_mem_nhds hT) 0)]
  have hz := eq_on_integralH1 (q.comp R) 0 (fun y => -v y)
    (by intro p;rw [he,AddMonoidHom.zero_apply];abel) z
  refine congr (g := R z.val) ?_ ((QuotientAddGroup.eq_zero_iff _).mp hz)
  filter_upwards [hx] with t ht
  rw [← (hL t ht).1]
  rfl

theorem analytic (a : A.relativeOn Prod.fst B) (r : presents A P B)
    (x : E) (hx : B ∈ 𝓝 x) : HolCharacterAt (fun t => monodromy (P t)) x := by
  intro z
  refine A.regular a r x hx (analyticScalars x) ?_ ?_ z
  · intro f g e hg
    change DifferentiableAt ℂ (fun t => value (g t)) x at hg
    exact hg.congr_of_eventuallyEq (e.mono fun _ ht => congrArg value ht)
  · intro i j y hi hj
    obtain ⟨h,dh,he⟩ := a i j (x,y) (mem_of_mem_nhds hx) hi hj
    have c : Continuous (fun t : E => (t,y)) := continuous_id.prodMk continuous_const
    exact dh.congr_of_eventuallyEq (((c.tendsto x).eventually he).mono
      fun _ ht => congrArg value ht)

private def constantScalars (x : E) : AddSubgroup (E → UnitsA) where
  carrier := {f | constantAt f x}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg
    exact (Filter.Eventually.and hf hg).mono (fun _ h => congrArg₂ (· + ·) h.1 h.2)
  neg_mem' := by
    intro f hf
    exact Filter.Eventually.mono hf (fun _ h => congrArg Neg.neg h)

theorem isomonodromy (b : Mark X) (a : A.absoluteOn (Prod.fst ⁻¹' B)) (r : presents A P B)
    (x : E) (hx : B ∈ 𝓝 x) : constantAt (fun t => monodromy (P t)) x := by
  have h (z : IntegralH1 X) : constantAt (fun t => monodromy (P t) z) x := by
    refine A.regular (A.constant_relative a) r x hx (constantScalars x) ?_ ?_ z
    · intro f g e hg
      change constantAt g x at hg
      exact (e.and hg).mono fun _ h => h.1.trans (h.2.trans e.self_of_nhds.symm)
    · intro i j y hi hj
      have c : Continuous (fun t : E => (t,y)) := continuous_id.prodMk continuous_const
      exact (c.tendsto x).eventually (a i j (x,y) (show x ∈ B from mem_of_mem_nhds hx) hi hj)
  filter_upwards [eventually_all.mpr (fun i => h (b.gen i))] with t ht
  exact b.agree ht

end FrameCover

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end

/-! Construction of the relative horizontal atlases from the topological
monodromy classes. Holomorphic dependence is proved on the total product,
and absolute flatness is proved for locally constant characters. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem markedRealization (D : FiberData X) (P : E → DeRham X) :
    ∃ A : FrameCover (E × X), (∀ B, presents A P B) ∧
      (∀ B, (∀ t ∈ B, HolCharacterAt (fun u => monodromy (P u)) t) →
        A.relativeOn Prod.fst B) ∧
      (∀ B, (∀ t ∈ B, constantAt (fun u => monodromy (P u)) t) →
        A.absoluteOn (Prod.fst ⁻¹' B)) := by
  obtain ⟨U,w,hw,hs⟩ := D.horizontal
  let F (t : E) := D.a.construct (monodromy (P t))
  let A : FrameCover (E × X) := {
    U := fun i => Prod.snd ⁻¹' U i.2
    weight := fun i z => F z.1 (w i.2 z.2)
    openU := fun i => (hw i.2).1.preimage continuous_snd
    mem := fun i => (hw i.2).2.1 }
  have change (i j y : E × X) (hi : y ∈ A.U i) (hj : y ∈ A.U j) :
      ∃ z : IntegralH1 X, ∀ᶠ q in 𝓝 y,
        A.weight i q - A.weight j q = monodromy (P q.1) z := by
    refine ⟨D.a.retract (w i.2 y.2 - w j.2 y.2),?_⟩
    filter_upwards [(continuous_snd.tendsto y).eventually (hs i.2 j.2 y.2 hi hj)] with q hq
    change F q.1 (w i.2 q.2) - F q.1 (w j.2 q.2) = F q.1 (w i.2 y.2 - w j.2 y.2)
    rw [← map_sub,hq]
  refine ⟨A,?_,?_,?_⟩
  · intro B t _
    refine ⟨F t,D.a.holonomyEquiv.symm_apply_apply (P t),?_⟩
    exact fun i p hp => frame_formula (hw i).2.2 (F t) p hp
  · intro B h i j y hy hi hj
    obtain ⟨z,hz⟩ := change i j y hi hj
    exact ⟨fun t => monodromy (P t) z,h _ hy z,hz⟩
  · intro B h i j y hy hi hj
    obtain ⟨z,hz⟩ := change i j y hi hj
    filter_upwards [hz,(continuous_fst.tendsto y).eventually (h y.1 hy)] with q hq eq
    exact hq.trans ((DFunLike.congr_fun eq z).trans hz.self_of_nhds.symm)

theorem markedHolomorphic (D : FiberData X) (P : E → DeRham X) (B : Set E) (ho : IsOpen B) :
    (∃ A : FrameCover (E × X), A.relativeOn Prod.fst B ∧ presents A P B) ↔
      ∀ t ∈ B, HolCharacterAt (fun u => monodromy (P u)) t := by
  constructor
  · rintro ⟨A,h,r⟩ t ht
    exact A.analytic h r t (ho.mem_nhds ht)
  · intro h
    obtain ⟨A,r,a,_⟩ := markedRealization D P
    exact ⟨A,a B h,r B⟩

theorem markedHorizontal (D : FiberData X) (P : E → DeRham X) (B : Set E) (ho : IsOpen B) :
    (∃ A : FrameCover (E × X), A.absoluteOn (Prod.fst ⁻¹' B) ∧ presents A P B) ↔
      ∀ t ∈ B, constantAt (fun u => monodromy (P u)) t := by
  constructor
  · rintro ⟨A,h,r⟩ t ht
    exact A.isomonodromy D.b h r t (ho.mem_nhds ht)
  · intro h
    obtain ⟨A,r,_,a⟩ := markedRealization D P
    exact ⟨A,a B h,r B⟩

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
