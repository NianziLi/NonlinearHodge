import ComplexFiberBundle.Geometry.PeriodMaps.StalkPeriods
import ComplexFiberBundle.Geometry.PeriodMaps.IntegralRepresentatives
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionPeriods

/-! On the punctured parameter line, compare actual gauge-trivialized
frames on the curve with the period exponential in the flat moduli space. -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a : Logarithms hf V} {α : LocalForms hf a}
    {c : BasicCocycle hf V}


open FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped unitInterval

/-- The chosen horizontal charts are restrictions of the original
primitive charts. Their transitions are those of the gauge c/t. -/
def FiberTransitions (t : S → ℂ) (c : BasicCocycle hf V) (s : V)
    (L : FlatPeriods.AbsoluteLine (CurveFiber f s.val)) : Prop :=
  ∃ r : CurveFiber f s.val → c.I,
    (∀ i x, x ∈ L.1.U i ↔ x.val ∈ c.patch (r i)) ∧
    ∀ i j x, x ∈ L.1.U i → x ∈ L.1.U j →
      L.1.weight j x - L.1.weight i x =
        expUnit ((t s.val)⁻¹ * c.val (r i) (r j) x.val)

variable (family : SmoothProjectiveCurves f)

def fiberCode (c : BasicCocycle hf V) (s : V) : Rep (CurveFiber f s.val) ℂ :=
  Flat.traceCode E (productsOfCurve family) s.property
    (GeometricLeray.encode (invCoeff_germs f (analyticCoordinates E)) c _
      (freeLift_diff c))

theorem fiberCode_specialization (c : BasicCocycle hf V) (s : V) :
    Flat.specialization E (productsOfCurve family) s.val
      (((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family c)).val s) =
      cls (complexCoeff (CurveFiber f s.val)) (fiberCode hf family c s) := by
  let q := GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl c)
  have he : ((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family c)).val s =
      openGerm hf.continuous _ V q s.property :=
    congrArg (fun l => l.val s) ((flatEquiv E family V).apply_symm_apply
      (continuousEta hf.continuous _ V q))
  rw [he]
  rfl

theorem horizontal_restriction (t : S → ℂ) (c : BasicCocycle hf V) (s : V) :
    ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
      FiberTransitions hf t c s L ∧
      FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
        FlatPeriods.exponential
          ((t s.val)⁻¹ • complexEval _ (cls _ (fiberCode hf family c s))) := by
  let Y := CurveFiber f s.val
  have hm (x : Y) : x.val ∈ preOpen hf.continuous V := by
    change f x.val ∈ V
    rw [x.property]
    exact s.property
  let r (x : Y) := pick c x.val (hm x)
  let U : Y → Set Y := fun i => Subtype.val ⁻¹' (c.patch (r i) : Set X)
  have ho (i : Y) : IsOpen (U i) := (c.patch (r i)).isOpen.preimage continuous_subtype_val
  have hi (i : Y) : i ∈ U i := pick_mem c i.val (hm i)
  let u := (t s.val)⁻¹
  let a := fiberCode hf family c s
  let w (i x : Y) := u * a.rep i x
  have jump (i j x : Y) (hx : x ∈ U i) (hy : x ∈ U j) :
      w j x - w i x = u * c.val (r i) (r j) x.val := by
    change u * selected c (freeLift c) j.val x.val -
      u * selected c (freeLift c) i.val x.val = _
    rw [selected_on c _ _ (hm j),selected_on c _ _ (hm i),← mul_sub]
    exact congrArg (u * ·) (freeLift_diff c (r i) (r j) x.val (hm x) hx hy)
  have hs (i j x : Y) (hx : x ∈ U i) (hy : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, w j y - w i y = w j x - w i x := by
    obtain ⟨d,hd⟩ := Flat.locally_constant E (productsOfCurve family) x
      (c.reg (r i) (r j) x.val (hm x) hx hy)
    filter_upwards [(ho i).eventually_mem hx,(ho j).eventually_mem hy,hd] with y yi yj e
    rw [jump i j y yi yj,jump i j x hx hy]
    exact congrArg (u * ·) (e.trans hd.self_of_nhds.symm)
  have hc : CompatiblePotentials U w := by
    intro i j x hx hy
    filter_upwards [hs j i x hy hx] with y e
    calc
      _ = (w i y - w j y) - (w i x - w j x) + (w j y - w j x) := by abel
      _ = _ := by rw [e,sub_self,zero_add]
  obtain ⟨F,hF⟩ := exists_descendPotentials U ho (fun i => ⟨i,hi i⟩) w hc
  let L : FlatPeriods.FrameCover Y := ⟨U,fun i y => expUnit (w i y),ho,hi⟩
  have ha : L.absolute := by
    intro i j x hx hy
    filter_upwards [hs j i x hy hx] with y e
    exact (map_sub expUnit _ _).symm.trans
      ((congrArg expUnit e).trans (map_sub expUnit _ _))
  have hr : L.carries (expUnit.comp F) := by
    intro i p hp
    rw [AddMonoidHom.comp_apply,hF i p hp,map_sub]
  refine ⟨⟨L,ha⟩,⟨r,fun _ _ => Iff.rfl,?_⟩,?_⟩
  · intro i j x hx hy
    exact (map_sub expUnit _ _).symm.trans (congrArg expUnit (jump i j x hx hy))
  · rw [FlatPeriods.FrameCover.carries.unique (FlatPeriods.carries_transport ⟨L,ha⟩) hr]
    apply AddMonoidHom.ext
    intro z
    let b : Rep Y ℂ := scaleCode (complexCoeff Y) u a
    have hb : Tracks b F := fun i => ⟨U i,ho i,hi i,hF i⟩
    change expUnit (F z.val) = FlatPeriods.expUnit (u * cycles a z)
    rw [← hb.cycles_eq,cycles_map a (u • AddMonoidHom.id ℂ) b (fun _ _ => rfl),exp_compat]
    rfl

/-- The scaled period of the resolved cocycle gives precisely the rank-one
de Rham point in the frames of the punctured gauge. -/
theorem scaled_periods (t : S → ℂ) (c : BasicCocycle hf V) (B : FlatPeriods.HolomorphicComparison f) (s : V) :
    ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
      FiberTransitions hf t c s L ∧
      FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
        (FlatPeriods.reduce ((t s.val)⁻¹ • complexEval _
          (Flat.specialization E (productsOfCurve family) s.val
            (((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family c)).val s)))) := by
  rw [fiberCode_specialization hf family c s]
  obtain ⟨L,hL,hm⟩ := horizontal_restriction hf family t c s
  refine ⟨L,hL,?_⟩
  apply (FlatPeriods.atlasEquiv (B.localContractions s.val)).injective
  rw [B.C.lift_atlas]
  apply (B.C.data s.val).a.holonomyEquiv.injective
  change FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
    FlatPeriods.monodromy (B.C.compare s.val _)
  rw [hm]
  apply AddMonoidHom.ext
  intro z
  exact FlatPeriods.value_injective (B.C.formula s.val _ z).symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

/-- The gauge to horizontal local forms and the rank-one period point agree
on exactly the same c/t charts. -/
theorem punctured_periods (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0)
    (P : Resolves hf t a α c) (B : FlatPeriods.HolomorphicComparison f) (s : V) :
    Nonempty (Gauge hf t a α (asLog hf (basicDivide hf ht hn c))
      (zeroForms hf (asLog hf (basicDivide hf ht hn c)))) ∧
    ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
      FiberTransitions hf t c s L ∧
      FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
        (FlatPeriods.reduce ((t s.val)⁻¹ • complexEval _
          (Flat.specialization E (productsOfCurve family) s.val
            (((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family c)).val s)))) :=
  ⟨⟨horizontal hf ht hn P⟩,scaled_periods hf family t c B s⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
