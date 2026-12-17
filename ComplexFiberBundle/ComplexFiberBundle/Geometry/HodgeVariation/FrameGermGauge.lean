import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFiberCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

/-- A local frame at the point together with its projection law in a neighborhood. -/
def FrameGerm (A : Atlas P E S G ι) (d : OpenPartialHomeomorph S ℂ)
    (u : FixedTensor ι E Z) (σ : ℂ → P) (z : ℂ) (a : Z) : Prop :=
  inFrame A d u σ z a ∧ A.π ∘ σ =ᶠ[𝓝 z] d.symm

omit [Group G] [TopologicalSpace G] in
theorem FrameGerm.map (hs : FrameGerm A d u σ z a) {f : P ≃ₜ P}
    (hp : ∀ p, A.π (f p) = A.π p) (hf : transportsTensor A u v f) :
    FrameGerm A d v (f ∘ σ) z a := by
  obtain ⟨⟨hz,hp',hc,hj⟩,hne⟩ := hs
  refine ⟨⟨hz, (hp _).trans hp', f.continuous.continuousAt.comp hc, ?_⟩, ?_⟩
  · intro j hj'
    obtain ⟨i,hi⟩ := A.cover (σ z)
    obtain ⟨hd,ha⟩ := hj i hi
    let s := A.c i ∘ σ
    let t := A.c j ∘ f ∘ σ
    let g := fun x => A.c j (f ((A.c i).symm x))
    have hs : (A.c i).symm (s z) = σ z := (A.c i).left_inv hi
    have ht : t =ᶠ[𝓝 z] g ∘ s := by
      filter_upwards [hc.eventually ((A.c i).open_source.mem_nhds hi)] with y hy
      simp only [t,g,s,Function.comp_apply,(A.c i).left_inv hy]
    obtain ⟨hg,hφ⟩ := hf i j (s z) ((A.c i).map_source hi) (by rw [hs]; exact hj')
    have hgt : HasFDerivAt t ((fderiv ℝ g (s z)).comp (fderiv ℝ s z)) z :=
      (((hg.differentiableAt (by simp)).hasFDerivAt).comp z hd.hasFDerivAt).congr_of_eventuallyEq ht
    refine ⟨hgt.differentiableAt,?_⟩
    intro w
    have hv := hφ (fderiv ℝ s z w)
    have hv' : v.Φ j (t z) (fderiv ℝ g (s z) (fderiv ℝ s z w)) = w • a := by
      rw [ht.self_of_nhds]
      exact hv.2.symm.trans (ha w).2
    change fderiv ℝ t z (Complex.I*w) = v.J j (t z) (fderiv ℝ t z w) ∧
      v.Φ j (t z) (fderiv ℝ t z w) = w • a
    rw [hgt.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    refine ⟨?_,hv'⟩
    rw [(ha w).1,ht.self_of_nhds]
    exact hv.1
  · filter_upwards [hne] with w hw
    exact (hp _).trans hw

/-- Coordinate values defined by any local section of this tensor. -/
def squareValues (hc : ComplexSemisimple H e) (A : Atlas P E S G ι)
    (d : OpenPartialHomeomorph S ℂ) (z : ℂ) (u : FixedTensor ι E Z) : Set ℂ :=
  {x | ∃ σ a, FrameGerm A d u σ z a ∧ x = hc.chartKilling a a}

theorem squareValues_gauge (hc : ComplexSemisimple H e) (hg : gaugeIso A u v)
    (d : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    squareValues hc A d z u = squareValues hc A d z v := by
  obtain ⟨f,hp,_,h₁,h₂⟩ := hg
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,a,hσ,rfl⟩
    exact ⟨_,a,hσ.map hp h₁,rfl⟩
  · rintro _ ⟨τ,b,hτ,rfl⟩
    have hp' (p : P) : A.π (f.symm p) = A.π p := by
      simpa only [f.apply_symm_apply] using (hp (f.symm p)).symm
    exact ⟨_,b,hτ.map hp' h₂,rfl⟩

def classValues (hc : ComplexSemisimple H e) (k : κ) (z : ℂ) :
    stableClasses A c H e F → Set ℂ :=
  Quot.lift (fun u : Subtype (stablePair A c H e F) => squareValues hc A (c k) z u.val)
    (fun _ _ hg => squareValues_gauge hc hg (c k) z)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
