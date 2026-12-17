import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIdentityRealForm

/-!
Identify the real form in a centred orbit chart with the intrinsic
one defined by holomorphic one-parameter subgroups. The chart change
to exponential coordinates has complex-linear derivative at zero.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

private theorem splitInCoordinates {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (B L : Submodule ℝ E) (A : E →L[ℂ] E) (hi : Function.Injective A)
    (ha : ∀ x ∈ B, A x ∈ L)
    (hb : ∀ y ∈ L, ∃ x ∈ B, A x = y)
    (hd : Disjoint L (imaginary L)) (ht : L ⊔ imaginary L = ⊤) (X : E) :
    ∃! p : B × B, X = (p.1 : E) + Complex.I • (p.2 : E) := by
  have h : A X ∈ L ⊔ imaginary L := ht.symm ▸ Submodule.mem_top
  obtain ⟨v,hv,w,⟨u,hu,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  change v + Complex.I • u = A X at he
  obtain ⟨x,hx,ex⟩ := hb v hv
  obtain ⟨y,hy,ey⟩ := hb u hu
  have hxye : X = x + Complex.I • y := by
    apply hi
    rw [map_add,map_smul,ex,ey,he]
  refine ⟨(⟨x,hx⟩,⟨y,hy⟩),hxye,?_⟩
  rintro ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩ he'
  change X = a + Complex.I • b at he'
  have ee := congrArg A (he'.symm.trans hxye)
  rw [map_add,map_add,map_smul,map_smul] at ee
  have hs : A a - A x = Complex.I • (A y - A b) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (ee.trans (add_comm _ _))
  have hx' := Submodule.disjoint_def.mp hd _
    (L.sub_mem (ha a ha') (ha x hx))
    (show A a - A x ∈ imaginary L from
      ⟨A y - A b,L.sub_mem (ha y hy) (ha b hb'),hs.symm⟩)
  have ea : a = x := hi (sub_eq_zero.mp hx')
  have eb : b = y := smul_right_injective E Complex.I_ne_zero
    (add_left_cancel (show x + Complex.I • b = x + Complex.I • y by
      simpa only [ea] using he'.symm.trans hxye))
  exact Prod.ext (Subtype.ext ea) (Subtype.ext eb)

section Curves
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (P : LieChart G E) (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))

/-- Velocities of the same curves in the two charts. The eventual
subgroup condition in the orbit chart suffices, since we can set the
curve to the identity away from the germ at zero. -/
private theorem compareTangentCharts
    (hf : DifferentiableAt ℂ (fun z => c.exp.symm (P.e.symm z)) 0)
    (hg : DifferentiableAt ℝ (fun z => P.e (c.exp z)) 0) :
    ∃ A : E →L[ℂ] E, Function.Injective A ∧
      (∀ x ∈ P.lie K, A x ∈ compactLie c K hK) ∧
      ∀ y ∈ compactLie c K hK, ∃ x ∈ P.lie K, A x = y := by
  let A := fderiv ℂ (fun z => c.exp.symm (P.e.symm z)) 0
  let B := fderiv ℝ (fun z => P.e (c.exp z)) 0
  have hz : c.exp.symm 1 = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have ht : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have forth {γ : ℝ → G} {x : E} (u : P.Curve γ x) :
      HasDerivAt (fun t => c.exp.symm (γ t)) (A x) 0 := by
    have hf' : HasFDerivAt (fun z => c.exp.symm (P.e.symm z))
        (A.restrictScalars ℝ) (P.e (γ 0)) := by
      rw [u.start,P.centre]
      exact hf.hasFDerivAt.restrictScalars ℝ
    refine (hf'.comp_hasDerivAt 0 u.speed).congr_of_eventuallyEq ?_
    filter_upwards [u.inverse_chart] with t he
    exact congrArg c.exp.symm he.symm
  have back {γ : ℝ → G} {y : E} (h₀ : γ 0 = 1) (hc : ContinuousAt γ 0)
      (u : HasDerivAt (fun t => c.exp.symm (γ t)) y 0) : P.Curve γ (B y) := by
    have hg' : HasFDerivAt (fun z => P.e (c.exp z)) B (c.exp.symm (γ 0)) := by
      rw [h₀,hz]
      exact hg.hasFDerivAt
    refine ⟨h₀,hc,(hg'.comp_hasDerivAt 0 u).congr_of_eventuallyEq ?_⟩
    have hm : γ 0 ∈ c.exp.target := by rw [h₀]; exact ht
    filter_upwards [hc (c.exp.open_target.mem_nhds hm)] with t he
    exact congrArg P.e (c.exp.right_inv he).symm
  have inv (x : E) : B (A x) = x := by
    have u := P.line x
    exact (back u.start u.cont (forth u)).speed.unique u.speed
  have tangent (y : E) :
      y ∈ compactLie c K hK ↔
        ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ t, γ t ∈ K) ∧ ContinuousAt γ 0 ∧
          HasDerivAt (fun t => c.exp.symm (γ t)) y 0 := by
    simpa only [OneMemClass.coe_one,inv_one,mul_one] using rightTangent c K hK 1 y
  refine ⟨A,Function.LeftInverse.injective (g := B) inv,?_,?_⟩
  · rintro x ⟨γ,u,hγ⟩
    classical
    let δ (t : ℝ) := if γ t ∈ K then γ t else 1
    have e : δ =ᶠ[𝓝 0] γ := hγ.mono fun t ht => ite_eq_left ht
    refine (tangent _).mpr ⟨δ,e.self_of_nhds.trans u.start,?_,
      u.cont.congr e.symm,(forth u).congr_of_eventuallyEq ?_⟩
    · intro t
      unfold δ
      split
      · assumption
      · exact K.one_mem
    · exact e.mono fun t h => congrArg c.exp.symm h
  · intro y hy
    obtain ⟨γ,h₀,hγ,hc,u⟩ := (tangent y).mp hy
    have v := back h₀ hc u
    exact ⟨B y,⟨γ,v,Eventually.of_forall hγ⟩,(forth v).unique u⟩

end Curves

/-- A compact real form in the intrinsic one-parameter-subgroup sense
gives the unique real and imaginary decomposition used by the orbit chart. -/
theorem orbitRealForm (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (h : CompactRealForm G.model K) (P : LieChart G.carrier G.model)
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (hc : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0) : P.RealForm K := by
  let _ : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hf : DifferentiableAt ℂ (fun z => c.exp.symm (P.e.symm z)) 0 := by
    have d : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm (P.e.symm 0) := by
      rw [P.symm_zero]
      exact di.self_of_nhds
    exact mdifferentiableAt_iff_differentiableAt.mp
      (d.comp 0 (hc.mdifferentiableAt (by simp)))
  have hg : DifferentiableAt ℝ (fun z => P.e (c.exp z)) 0 := by
    have d : MDifferentiableAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) c.exp 0 := by
      have h₀ := hol 0
      rw [mdifferentiableAt_iff] at h₀ ⊢
      exact ⟨h₀.1,h₀.2.restrictScalars ℝ⟩
    have e : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ P.e (c.exp 0) := by
      rw [c.exp_zero]
      exact contMDiffAt_of_mem_maximalAtlas hr P.one_mem
    exact mdifferentiableAt_iff_differentiableAt.mp ((e.mdifferentiableAt (by simp)).comp 0 d)
  obtain ⟨A,hi,hA,hB⟩ := compareTangentCharts P c K hK hf hg
  obtain ⟨_,L,hL,hdj,ht⟩ := h
  have eq : L = compactLie c K hK :=
    SetLike.coe_injective (hL.trans (lie_eq_subgroupLie (G := G) c K hK hd hol ha).symm)
  subst L
  exact ⟨hK,splitInCoordinates (P.lie K) _ A hi hA hB hdj ht⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
