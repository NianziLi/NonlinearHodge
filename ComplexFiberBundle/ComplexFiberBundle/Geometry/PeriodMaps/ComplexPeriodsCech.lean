import ComplexFiberBundle.Geometry.PeriodMaps.PathCech
import ComplexFiberBundle.Geometry.PeriodMaps.CoefficientSpaces
import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicUnitExponential

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]

open DirectImage RealPeriod Cohomology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

/-- Evaluation is complex-linear for the vector space structure on
the unrestricted-function resolution used by the Hodge projection. -/
def complexEval (X : Type) [TopologicalSpace X] : TopOne X →ₗ[ℂ] Periods X where
  toFun := evaluate X ℂ
  map_add' u v := by
    obtain ⟨p,rfl⟩ := exists_code _ u
    obtain ⟨q,rfl⟩ := exists_code _ v
    rw [← cls_add]
    exact AddMonoidHom.ext (cycles_add p q (sumCode (complexCoeff X) p q) (fun _ _ => rfl))
  map_smul' c u := by
    obtain ⟨p,rfl⟩ := exists_code _ u
    rw [← cls_smul]
    exact AddMonoidHom.ext (cycles_map p (c • (AddMonoidHom.id ℂ))
      (scaleCode (complexCoeff X) c p) (fun _ _ => rfl))

theorem complexEval_pull (f : C(Y,X)) (u : TopOne X) :
    complexEval Y (pull f f.continuous u) = (complexEval X u).comp (homology f) := by
  obtain ⟨p,rfl⟩ := exists_code _ u
  exact AddMonoidHom.ext (cycles_pull p f (pullCode f f.continuous p) (fun _ _ => rfl))

variable [ConnectedSpace X] (hl : HasLocalContractions X)

def complexEquiv : Periods X ≃ₗ[ℂ] TopOne X :=
  (LinearEquiv.ofBijective (complexEval X) (evaluate_bijective hl)).symm

theorem complexEquiv_pull [ConnectedSpace Y] (hy : HasLocalContractions Y)
    (f : C(Y,X)) (v : Periods X) :
    pull f f.continuous (complexEquiv hl v) = complexEquiv hy (v.comp (homology f)) := by
  apply (complexEquiv hy).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change complexEval Y _ = _
  rw [complexEval_pull]
  exact congrArg (fun m : Periods X => m.comp (homology f))
    ((complexEquiv hl).symm_apply_apply v)

theorem complexEquiv_cls (v : Periods X) (a : Rep X ℂ) :
    complexEquiv hl v = cls (complexCoeff X) a ↔ ∀ z, v z = cycles a z :=
  by
    rw [← LinearEquiv.eq_symm_apply]
    exact ⟨fun h => DFunLike.congr_fun h,fun h => AddMonoidHom.ext h⟩

/-- Coefficient inclusion on locally constant representatives. -/
def castRep (a : Rep X ℤ) : Rep X ℂ where
  rep x y := a.rep x y
  lift i _ := by
    obtain ⟨b,hb⟩ := a.lift i trivial
    refine ⟨fun y => (b y : ℂ),?_⟩
    filter_upwards [hb] with x hx
    obtain ⟨c,hc⟩ := hx
    refine ⟨(c : ℂ),?_⟩
    filter_upwards [hc] with y hy
    exact (Int.cast_sub _ _).symm.trans (congrArg Int.cast hy)

theorem complexEquiv_integral (v : Lattice X) (a : Rep X ℤ)
    (h : comparison hl ℤ v = clQ a) :
    complexEquiv hl (integral v) = cls _ (castRep a) := by
  apply (complexEquiv_cls hl _ _).mpr
  intro z
  rw [cycles_map a (Int.castRingHom ℂ).toAddMonoidHom (castRep a) (fun _ _ => rfl)]
  exact congrArg Int.cast ((comparison_eq hl v a).mp h z)

omit [ConnectedSpace X] in
theorem exp_compat (z : ℂ) : DirectImage.expUnit z = FlatPeriods.expUnit z := by
  apply DirectImage.uval_inj
  change Complex.exp (z * DirectImage.tau) = Complex.exp (DirectImage.tau * z)
  rw [mul_comm]

omit [ConnectedSpace X] in
/-- In the pointwise bases the horizontal frame is exp(2πi wᵢ).
Transition functions eⱼ/eᵢ have logarithm wⱼ−wᵢ, so the product of
transport factors uses the inverse transition when changing charts. -/
theorem horizontal_frames (a : Rep X ℂ) :
    ∃ L : AbsoluteLine X, (∀ i y, L.1.weight i y = DirectImage.expUnit (a.rep i y)) ∧
      monodromy (line (FlatPeriods.transport L)) = exponential (complexEval X (cls _ a)) := by
  obtain ⟨U,ho,hi,h⟩ := open_cover a
  have hc : CompatiblePotentials U a.rep := by
    intro i j x hx hy
    filter_upwards [overlap (a := a) (h i x hx) (h j x hy)] with y e
    calc
      _ = (a.rep i y - a.rep j y) - (a.rep i x - a.rep j x) +
            (a.rep j y - a.rep j x) := by abel
      _ = _ := by rw [e,sub_self,zero_add]
  obtain ⟨F,hF⟩ := exists_descendPotentials U ho (fun x => ⟨x,hi x⟩) a.rep hc
  let L : FrameCover X := ⟨U,fun i x => DirectImage.expUnit (a.rep i x),ho,hi⟩
  have ha : L.absolute := by
    intro i j x hx hy
    filter_upwards [overlap (a := a) (h i x hx) (h j x hy)] with y e
    exact (map_sub DirectImage.expUnit _ _).symm.trans
      ((congrArg DirectImage.expUnit e).trans (map_sub DirectImage.expUnit _ _))
  have hr : L.carries (DirectImage.expUnit.comp F) := by
    intro i p hp
    rw [AddMonoidHom.comp_apply,hF i p hp,map_sub]
  refine ⟨⟨L,ha⟩,fun i y => rfl,?_⟩
  rw [FrameCover.carries.unique (carries_transport ⟨L,ha⟩) hr]
  apply AddMonoidHom.ext
  intro z
  have htr : Tracks a F := fun i => ⟨U i,ho i,hi i,hF i⟩
  change DirectImage.expUnit (F z.val) = FlatPeriods.expUnit (cycles a z)
  rw [htr.cycles_eq,exp_compat]

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
