import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonHolProduct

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


variable {s₀ r : S}

namespace HolProduct
variable (T : HolProduct L A s₀) (N : Marking L A s₀)
    (hr : r ∈ T.U)

def project (z : Part L A T.U) := (T.τ z).2.val

def restore (hr : r ∈ T.U) (z : Part L A N.U) :=
  (T.τ.symm (⟨r,hr⟩,(N.τ z).2)).val


theorem project_base (z : Part L A T.U) : (T.project z).val.1 = s₀ :=
  (T.τ z).2.property

theorem restore_base (z : Part L A N.U) : (T.restore N hr z).val.1 = r := by
  let w : ↥T.U × FiberSpace L (curveCoordinates A) s₀ := (⟨r,hr⟩,(N.τ z).2)
  exact (T.base_eq (T.τ.symm w)).symm.trans
    (congrArg (fun p => p.1.val) (T.τ.apply_symm_apply w))

theorem left_fixed (z : Part L A T.U) (y : Part L A N.U)
    (hy : T.project z = y.val) (hz : z.val.val.1 = r) :
    T.restore N hr y = z.val := by
  have he : y = ⟨(T.τ z).2.val,by rw [(T.τ z).2.property];exact N.center⟩ :=
    Subtype.ext hy.symm
  have hu : (⟨r,hr⟩ : ↥T.U) = (T.τ z).1 := Subtype.ext ((T.base_eq z).trans hz).symm
  unfold restore
  rw [he,N.normal,hu]
  exact congrArg Subtype.val (T.τ.symm_apply_apply z)

theorem right_fixed (z : Part L A T.U) (y : Part L A N.U)
    (hz : T.restore N hr y = z.val) (hy : y.val.val.1 = s₀) :
    T.project z = y.val := by
  let v : FiberSpace L (curveCoordinates A) s₀ := ⟨y.val,hy⟩
  have he : N.τ y = (⟨s₀,N.center⟩,v) := N.normal v
  have hu : z = T.τ.symm (⟨r,hr⟩,(N.τ y).2) := Subtype.ext hz.symm
  unfold project
  rw [hu,T.τ.apply_symm_apply,he]

variable (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)

include hr N in
theorem vertical_coordinates (hx : (B.c x).1 = r)
    (hy : T.project ⟨chartPoint B x,by change (B.c x).1 ∈ T.U; rw [hx];exact hr⟩ =
      chartPoint D y) :
    ∃ (F : Coord B.D.dim → Coord D.D.dim) (G : Coord D.D.dim → Coord B.D.dim),
      F x.val = y.val ∧ G y.val = x.val ∧
      ContDiffAt ℝ ω F x.val ∧ ContDiffAt ℝ ω G y.val ∧
      (∀ᶠ z in 𝓝 x.val, ∃ (a : B.D.Pts) (b : D.D.Pts) (ha : (B.c a).1 ∈ T.U),
        a.val = z ∧ b.val = F z ∧ T.project ⟨chartPoint B a,ha⟩ = chartPoint D b) ∧
      (∀ᶠ z in 𝓝 x.val, F z ∈ slice D s₀ ∧ (z ∈ slice B r → G (F z) = z)) ∧
      ∀ᶠ z in 𝓝 y.val, G z ∈ slice B r ∧ (z ∈ slice D s₀ → F (G z) = z) := by
  have hx' : (B.c x).1 ∈ T.U := hx.symm ▸ hr
  have hy' : (D.c y).1 = s₀ := by
    change (chartPoint D y).val.1 = s₀
    rw [← hy,T.project_base]
  have hm : (D.c y).1 ∈ N.U := hy'.symm ▸ N.center
  obtain ⟨F,hF,dF,eF⟩ := read_open T.isOpen T.project T.forward B D x y hx' hy
  have hG₀ : T.restore N hr ⟨chartPoint D y,hm⟩ = chartPoint B x :=
    T.left_fixed N hr ⟨chartPoint B x,hx'⟩ ⟨chartPoint D y,hm⟩ hy hx
  obtain ⟨G,hG,dG,eG⟩ := read_open N.openU (T.restore N hr)
    (fun P q hq => T.inverse P (fun _ => ⟨r,hr⟩) (fun t => (N.τ (q t)).2)
      (BasePlot.const A P r) (N.forward P q hq).2) D B y x hm hG₀
  have tF : Tendsto F (𝓝 x.val) (𝓝 y.val) := hF ▸ dF.continuousAt.tendsto
  have tG : Tendsto G (𝓝 y.val) (𝓝 x.val) := hG ▸ dG.continuousAt.tendsto
  refine ⟨F,G,hF,hG,dF,dG,eF,?_,?_⟩
  · filter_upwards [eF,tF.eventually eG] with z hf hg
    obtain ⟨a,b,ha,ea,eb,e⟩ := hf
    obtain ⟨b',a',hb,eb',ea',e'⟩ := hg
    have he : b' = b := Subtype.ext (eb'.trans eb.symm)
    subst b'
    refine ⟨⟨b,eb,?_⟩,?_⟩
    · change (chartPoint D b).val.1 = s₀
      rw [← e,T.project_base]
    · rintro ⟨w,hw,h⟩
      have ew : w = a := Subtype.ext (hw.trans ea.symm)
      subst w
      have eq := T.left_fixed N hr ⟨chartPoint B a,ha⟩ ⟨chartPoint D b,hb⟩ e h
      have h' : a' = a := B.inj (congrArg Subtype.val (e'.symm.trans eq))
      exact ea'.symm.trans ((congrArg Subtype.val h').trans ea)
  · filter_upwards [eG,tG.eventually eF] with z hg hf
    obtain ⟨b,a,hb,eb,ea,e⟩ := hg
    obtain ⟨a',b',ha,ea',eb',e'⟩ := hf
    have he : a' = a := Subtype.ext (ea'.trans ea.symm)
    subst a'
    refine ⟨⟨a,ea,?_⟩,?_⟩
    · change (chartPoint B a).val.1 = r
      rw [← e,T.restore_base]
    · rintro ⟨w,hw,h⟩
      have ew : w = b := Subtype.ext (hw.trans eb.symm)
      subst w
      have eq := T.right_fixed N hr ⟨chartPoint B a,ha⟩ ⟨chartPoint D b,hb⟩ e h
      have h' : b' = b := D.inj (congrArg Subtype.val (e'.symm.trans eq))
      exact eb'.symm.trans ((congrArg Subtype.val h').trans eb)
end HolProduct

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
