import ComplexFiberBundle.Geometry.FlatBundles.MonodromyOnTheFiber

/-! Continuation in the original total space and its local differential. -/

open Filter Set CategoryTheory
open scoped Manifold ContDiff Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.Lemma320

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {S : ComplexManifold.{u}} (X Y : CompleteBundle S)

open scoped unitInterval

variable {s : S.carrier} (γ : Path s s)

/-- In the horizontal product charts a horizontal path has a locally
constant fiber coordinate. This makes sense for continuous paths. -/
def Parallel (c : I → X.total.carrier) : Prop :=
  ∀ (t : I) (i : S.carrier), γ t ∈ (X.horizontalProducts.chart i).baseSet →
    ∃ y : X.fiber.carrier, ∀ᶠ r in 𝓝 t,
      c r = (X.horizontalProducts.chart i).toOpenPartialHomeomorph.symm (γ r,y)

/-- The local section followed by the path is holomorphic and its
derivative is the given splitting at every nearby point. -/
theorem localHorizontal {c : I → X.total.carrier} (hc : Parallel X γ c) (t : I) :
    ∃ plaque : S.carrier → X.total.carrier, c =ᶠ[𝓝 t] plaque ∘ γ ∧
      ∀ᶠ b in 𝓝 (γ t), X.projection.toFun (plaque b) = b ∧
        MDifferentiableAt 𝓘(ℂ,S.model) 𝓘(ℂ,X.total.model) plaque b ∧
        ∀ v, mfderiv 𝓘(ℂ,S.model) 𝓘(ℂ,X.total.model) plaque b v = (X.lift (plaque b)).val v := by
  let A := X.horizontalProducts
  let i := A.indexAt (γ t)
  obtain ⟨y,hy⟩ := hc t i (A.covers _)
  refine ⟨fun b => (A.chart i).toOpenPartialHomeomorph.symm (b,y),hy,?_⟩
  filter_upwards [(A.chart i).open_baseSet.mem_nhds (A.covers (γ t))] with b hb
  exact ⟨(A.chart i).proj_symm_apply' hb,A.plaque_diff i hb y,A.horizontal i b hb y⟩

theorem parallelContinuous {c : I → X.total.carrier} (hc : Parallel X γ c) :
    Continuous c := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨plaque,he,h⟩ := localHorizontal X γ hc t
  exact (h.self_of_nhds.2.1.continuousAt.comp γ.continuous.continuousAt).congr he.symm

theorem parallelUnique {c d : I → X.total.carrier}
    (hc : Parallel X γ c) (hd : Parallel X γ d) (h : c 0 = d 0) : c = d := by
  let W := {t | c t = d t}
  have cl : IsClosed W := isClosed_eq (parallelContinuous X γ hc) (parallelContinuous X γ hd)
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let A := X.horizontalProducts
    let i := A.indexAt (γ t)
    have hi := A.covers (γ t)
    obtain ⟨y,hy⟩ := hc t i hi
    obtain ⟨z,hz⟩ := hd t i hi
    have e := hy.self_of_nhds.symm.trans ((show c t = d t from ht).trans hz.self_of_nhds)
    have eq : y = z := congrArg Prod.snd ((A.chart i).toOpenPartialHomeomorph.symm.injOn
      ((A.chart i).mem_target.mpr hi) ((A.chart i).mem_target.mpr hi) e)
    subst z
    filter_upwards [hy,hz] with r hr hr'
    exact hr.trans hr'.symm
  have hW : W = univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨0,h⟩
  funext t
  exact (show t ∈ W from hW.symm ▸ mem_univ t)

def along (x : Slice X s) (t : I) : X.total.carrier :=
  let A := X.horizontalProducts
  A.originalEquiv ⟨γ t,continuedValue X.fiber A.core A.flat γ t (identify X s x)⟩

theorem alongParallel (x : Slice X s) : Parallel X γ (along X γ x) := by
  let A := X.horizontalProducts
  let p (t : I) := continuedValue X.fiber A.core A.flat γ t (identify X s x)
  intro t i ht
  let label (r : I) := A.core.coordChange (A.indexAt (γ r)) i (γ r) (p r)
  refine ⟨label t,?_⟩
  have n : γ ⁻¹' (A.chart i).baseSet ∈ 𝓝 t :=
    ((A.chart i).open_baseSet.preimage γ.continuous).mem_nhds ht
  filter_upwards [ordConnectedComponent_mem_nhds.mpr n] with r hr
  have sub : uIcc t r ⊆ γ ⁻¹' (A.chart i).baseSet := hr
  have h := sub right_mem_uIcc
  have eq : label t = label r := by
    rcases le_total t r with le|le
    · rw [uIcc_of_le le] at sub
      exact continued_chart_constant X.fiber A.core A.flat γ i le sub (identify X s x)
    · rw [uIcc_of_ge le] at sub
      exact (continued_chart_constant X.fiber A.core A.flat γ i le sub (identify X s x)).symm
  rw [eq]
  let v : A.core.TotalSpace := ⟨γ r,p r⟩
  have he : A.chart i (A.originalEquiv v) = (γ r,label r) :=
    A.originalEquiv_in_chart v i h
  have hm : A.originalEquiv v ∈ (A.chart i).source := by
    apply (A.chart i).mem_source.mpr
    rw [A.originalEquiv_proj]
    exact h
  rw [← he]
  exact ((A.chart i).toOpenPartialHomeomorph.left_inv hm).symm

theorem alongZero (x : Slice X s) : along X γ x 0 = x.val := by
  unfold along
  dsimp only
  rw [γ.source,continuedValue_zero]
  exact congrArg Subtype.val ((identify X s).symm_apply_apply x)

theorem alongOne (x : Slice X s) : along X γ x 1 = (loopEndpoint X s γ x).val := by
  unfold along
  dsimp only
  rw [γ.target]
  rfl

/-- The action on the actual fiber is the endpoint of the unique
horizontal continuation for each loop. -/
theorem parallelMonodromy [ConnectedSpace S.carrier] (x : Slice X s) :
    ∃ c : I → X.total.carrier, Parallel X γ c ∧ c 0 = x.val ∧
      c 1 = (show Slice X s from
        ((((restriction S s).obj X).ρ (loopClass s γ)).asHom).toFun x).val ∧
      ∀ d, Parallel X γ d → d 0 = x.val → d = c :=
  ⟨along X γ x,alongParallel X γ x,alongZero X γ x,alongOne X γ x,
    fun _ hd h0 => parallelUnique X γ hd (alongParallel X γ x)
      (h0.trans (alongZero X γ x).symm)⟩

end ComplexFiberBundle.Geometry.FlatBundles.RiemannHilbert

end
