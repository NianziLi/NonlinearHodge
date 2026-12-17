import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


def Presents (H : D → SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (F : Coord C.D.dim → Coord B.D.dim) : Prop :=
  ∀ᶠ z in 𝓝 x.val, ∃ a : C.D.Pts, ∃ b : B.D.Pts,
    a.val = z ∧ b.val = F z ∧ H (C.c a) = chartPoint B b

def InverseOnFiber (H : D ≃ SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (s : S) (y : B.D.Pts) (g : Coord B.D.dim → Coord C.D.dim) : Prop :=
  ∀ᶠ t in 𝓝 y, (B.c t).1 = s →
    ∃ a : C.D.Pts, a.val = g t.val ∧ H.symm (chartPoint B t) = C.c a

/-- Smooth local section of the Dolbeault fibration through the chosen
point, in the base coordinates from the given projective family. -/
def LocalSection (p : D → S) (C : GeometricChart plots) (x : C.D.Pts)
    (A : SmoothProjectiveCurves f) (s : S) : Prop :=
  ∃ k : Coord (A.baseDimension s) → Coord C.D.dim, k 0 = x.val ∧ DifferentiableAt ℝ k 0 ∧
    ∀ᶠ z in 𝓝 (0 : Coord (A.baseDimension s)), ∃ a : C.D.Pts, a.val = k z ∧
      (EuclideanSpace.equiv (Fin (A.baseDimension s)) ℂ)
        ((A.localChart s).e (p (C.c a))) = z

private theorem lift_eventually {P : Parameter} (hp : IsOpen P.region) (x : P.Pts)
    {p : P.Pts → Prop} (h : ∀ᶠ t in 𝓝 x, p t) :
    ∀ᶠ v in 𝓝 x.val, ∃ t : P.Pts, t.val = v ∧ p t := by
  have hh := hp.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

variable (H : D ≃ SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts)
    {F : Coord C.D.dim → Coord B.D.dim} {r : Coord B.D.dim → Coord C.D.dim}
    {s : S}

private theorem fiber_equations (hy : (B.c y).1 = s)
    (hc : F x.val = y.val) (hf : ContinuousAt F x.val) (hr : ContinuousAt r y.val)
    (he : Presents H C B x F) (hi : InverseOnFiber H C B s y r) :
    (∀ᶠ z in 𝓝 x.val, (projectionIn B s ∘ F) z = 0 → r (F z) = z) ∧
    ∀ᶠ z in 𝓝 y.val, projectionIn B s z = 0 → F (r z) = z := by
  have ht : Tendsto F (𝓝 x.val) (𝓝 y.val) := hc ▸ hf.tendsto
  have ei := lift_eventually B.openD y ((projection_regular B y hy).2.2.and hi)
  have er : r y.val = x.val := by
    obtain ⟨a,b,ha,hb,h⟩ := he.self_of_nhds
    have ea : a = x := Subtype.ext ha
    have eb : b = y := Subtype.ext (hb.trans hc)
    subst a b
    obtain ⟨a',ha',h'⟩ := hi.self_of_nhds hy
    rw [← h,H.symm_apply_apply] at h'
    rw [← ha',C.inj h']
  have tr : Tendsto r (𝓝 y.val) (𝓝 x.val) := er ▸ hr.tendsto
  constructor
  · filter_upwards [he,ht.eventually ei] with z hz ht'
    rintro h0
    obtain ⟨a,b,ha,hb,h⟩ := hz
    obtain ⟨b',hb',hb0,hb1⟩ := ht'
    have eb : b' = b := Subtype.ext (hb'.trans hb.symm)
    subst b'
    obtain ⟨a',ha',h'⟩ := hb1 (hb0.mpr (by rw [hb]; exact h0))
    rw [← h,H.symm_apply_apply] at h'
    rw [hb,C.inj h'.symm] at ha'
    exact ha'.symm.trans ha
  · filter_upwards [ei,tr.eventually he] with z hz he'
    intro h0
    obtain ⟨b,hb,hb0,hb1⟩ := hz
    obtain ⟨a,ha,h⟩ := hb1 (hb0.mpr (by rw [hb]; exact h0))
    obtain ⟨a',b',ha',hb',h'⟩ := he'
    have ea : a' = a := Subtype.ext (ha'.trans (by rw [ha,hb]))
    rw [ea,← h,H.apply_symm_apply] at h'
    have eb : b = b' := B.inj (congrArg Subtype.val h')
    exact hb'.symm.trans ((congrArg Subtype.val eb).symm.trans hb)


private theorem projection_dol (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hsec : LocalSection p C x A s) (hf : ContDiffAt ℝ 1 ((projectionIn B s) ∘ F) x.val)
    (he : Presents H C B x F) :
    ∃ j : Coord (A.baseDimension s) →L[ℝ] Coord C.D.dim,
      ∀ u, fderiv ℝ (projectionIn B s ∘ F) x.val (j u) = u := by
  obtain ⟨k,hk,hdk,eh⟩ := hsec
  have ht : Tendsto k (𝓝 0) (𝓝 x.val) := hk ▸ hdk.continuousAt.tendsto
  have hh : id =ᶠ[𝓝 (0:Coord (A.baseDimension s))] (projectionIn B s ∘ F) ∘ k := by
    filter_upwards [eh,ht.eventually he] with z hz hz'
    obtain ⟨a,ha,h⟩ := hz
    obtain ⟨a',b,ha',hb,h'⟩ := hz'
    have ea : a' = a := Subtype.ext (ha'.trans ha.symm)
    have eq : (B.c b).1 = p (C.c a) := by
      rw [← ea,← ho,h']
      rfl
    rw [Function.comp_apply,Function.comp_apply,← hb,projectionIn_apply,eq]
    exact h.symm
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [← hk] at hd
  have hc := hd.comp 0 hdk.hasFDerivAt
  rw [hk] at hc
  have ee := (hc.congr_of_eventuallyEq hh).unique (hasFDerivAt_id _)
  exact ⟨fderiv ℝ k 0,fun u => DFunLike.congr_fun ee u⟩

variable [T2Space G] [ConnectedSpace G]

/-- In arbitrary actual de Rham quotient coordinates, with velocities
read using the de Rham equations, not a postulated dimension count. -/
theorem differential (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hy : (B.c y).1 = s) (hc : F x.val = y.val)
    (hsec : LocalSection p C x A s) (hf : ContDiffAt ℝ ω F x.val)
    (hr : DifferentiableAt ℝ r y.val)
    (he : Presents H C B x F) (hi : InverseOnFiber H C B s y r) :
    Function.Bijective (fderiv ℝ F x.val) := by
  obtain ⟨h0,hd,hez⟩ := projection_regular B y hy
  let q := projectionIn B s
  have hq : ContDiffAt ℝ 1 q y.val := by
    obtain ⟨U,hU,hoU,hyU⟩ := _root_.mem_nhds_iff.mp hd
    have h := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex hoU
      (show DifferentiableOn ℂ q U from fun z hz => (hU hz).differentiableWithinAt)
    exact ((h.contDiffAt (hoU.mem_nhds hyU)).restrict_scalars ℝ).of_le (by simp)
  have hq' : ContDiffAt ℝ 1 q (F x.val) := hc.symm ▸ hq
  have hp : ContDiffAt ℝ 1 (q ∘ F) x.val := hq'.comp _ (hf.of_le (by simp))
  obtain ⟨j,hj⟩ := projection_dol H C B x p ho hsec hp he
  obtain ⟨hL,hR⟩ := fiber_equations H C B x y hy hc hf.continuousAt hr.continuousAt he hi
  have hpx : (q ∘ F) x.val = 0 := by rw [Function.comp_apply,hc]; exact h0
  refine full_derivative (hf.differentiableAt (by simp)) (hc.symm ▸ hr)
      hp hpx j hj (hq'.differentiableAt one_ne_zero) EventuallyEq.rfl hL (hc.symm ▸ hR) ?_
  rw [hc]
  intro w hw
  have hw' : w ∈ verticalTangent B s y := by
    rw [(hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ).fderiv] at hw
    exact hw
  obtain ⟨γ,hγ,dγ,hπ⟩ := (fiberVelocity_iff genus hsemi B y hy w).mpr hw'
  have ht : Tendsto γ (𝓝 0) (𝓝 y) := hγ ▸
    (show ContinuousAt γ 0 from tendsto_subtype_rng.mpr dγ.continuousAt).tendsto
  refine ⟨fun t => (γ t).val,congrArg Subtype.val hγ,dγ,?_⟩
  filter_upwards [ht.eventually hez,hπ] with t h h'
  exact h.mp h'


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
