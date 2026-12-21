import NonlinearBKNMorphism.Analysis.ChernLu.ToledoCharacter
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Lie algebra cocycle of an invariant closed two-form

Pull the form back along an orbit map in a chart at the identity.
Invariance expresses this pullback in the left logarithmic derivative.
The Maurer–Cartan equation then converts closedness to the cyclic identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Coupling.Global Coupling.Associated
open scoped Manifold ContDiff Topology

variable {G E Y V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]

private def cocycleBilinear [FiniteDimensional ℝ V] (β : Coupling.TwoForm V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun a := (Graphs.Hamiltonian.bilinear β a).toContinuousLinearMap
    map_add' a b := by
      ext c
      exact LinearMap.congr_fun ((Graphs.Hamiltonian.bilinear β).map_add a b) c
    map_smul' r a := by
      ext c
      exact LinearMap.congr_fun ((Graphs.Hamiltonian.bilinear β).map_smul r a) c }

variable [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

private theorem gauge_cocycle {s : E} {g : E → G}
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g s) (he : ∀ v, gaugeForm E g s v = v)
    (W : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ v w, W v w = -W w v)
    (ζ : E → Coupling.TwoForm E) (hz : DifferentiableAt ℝ ζ s) (hd : extDeriv ζ s = 0)
    (ht : ∀ᶠ t in 𝓝 s, ∀ v w, ζ t ![v,w] = W (gaugeForm E g t v) (gaugeForm E g t w))
    (a b c : E) :
    W (commutator G a b) c + W (commutator G b c) a + W (commutator G c a) b = 0 := by
  let d (u v : E) := fderiv ℝ (fun t => gaugeForm E g t v) s u
  have der (u v w : E) :
      fderiv ℝ (fun t => ζ t ![v,w]) s u = W (d u v) w - W (d u w) v := by
    have eq : (fun t => ζ t ![v,w]) =ᶠ[𝓝 s]
        (fun t => W (gaugeForm E g t v) (gaugeForm E g t w)) :=
      ht.mono fun t h => h v w
    have h (x : E) := (gaugeForm_smooth hg x).differentiableAt (by simp)
    have f := (W.hasFDerivAt.comp s (h v).hasFDerivAt).clm_apply (h w).hasFDerivAt
    rw [eq.fderiv_eq]
    refine (DFunLike.congr_fun f.fderiv u).trans ?_
    change W (gaugeForm E g s v) (d u w) + W (d u v) (gaugeForm E g s w) = _
    rw [he, he, ha v, sub_eq_add_neg, add_comm]
  have comm (u v w : E) : W (commutator G u v) w = W (d v u) w - W (d u v) w := by
    have h := gaugeForm_flat hg u v
    rw [he, he] at h
    rw [eq_neg_of_add_eq_zero_right h, neg_sub, map_sub, sub_apply]
  have h := Coupling.extDeriv_constant_triple s hz a b c
  rw [hd, der, der, der] at h
  change (0 : ℝ) = _ at h
  rw [comm, comm, comm]
  linarith only [h]

variable [FiniteDimensional ℝ V]
    (η : Subfibrations.TwoForm V Y) (π : G → Y)
    (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ π)
    (hi : ∀ a : G, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ L ∧
      (∀ b, π (a * b) = L (π b)) ∧
      ∀ y v w, val η (L y) ![D V V L y v,D V V L y w] = val η y ![v,w])

include hp hi in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem orbit_transport (g : G) (u v : E) :
    val η (π 1) ![D E V π 1 (D E E (fun h : G => g⁻¹ * h) g u),
      D E V π 1 (D E E (fun h : G => g⁻¹ * h) g v)] =
    val η (π g) ![D E V π g u,D E V π g v] := by
  let k : G → G := fun h => g⁻¹ * h
  have hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k := contMDiff_const.mul contMDiff_id
  obtain ⟨L,hL,he,hi⟩ := hi g⁻¹
  have e : π ∘ k = L ∘ π := funext he
  have d (z : E) : D E V π 1 (D E E k g z) = D V V L (π g) (D E V π g z) := by
    have hr := mfderiv_comp g (hp.mdifferentiable (by simp) (k g))
      (hk.mdifferentiable (by simp) g)
    rw [e,mfderiv_comp g (hL.mdifferentiable (by simp) _) (hp.mdifferentiable (by simp) _)] at hr
    have hz := DFunLike.congr_fun hr.symm z
    change D E V π (k g) (D E E k g z) = _ at hz
    rw [show k g = 1 from inv_mul_cancel g] at hz
    exact hz
  rw [d,d,show π 1 = L (π g) by simpa using he g,hi]

/-- The pullback of a closed invariant two-form to the identity is a Lie algebra cocycle. -/
theorem closed_cocycle (η : Subfibrations.TwoForm V Y)
    (hs : Subfibrations.SmoothTwo η) (hd : Subfibrations.ClosedTwo η)
    (π : G → Y) (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ π)
    (hi : ∀ a : G, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ L ∧
      (∀ b, π (a * b) = L (π b)) ∧
      ∀ y v w, val η (L y) ![D V V L y v,D V V L y w] = val η y ![v,w])
    (a b c : E) :
    let W := fun u v => val η (π 1) ![D E V π 1 u,D E V π 1 v]
    W (commutator G a b) c + W (commutator G b c) a + W (commutator G c a) b = 0 := by
  let e := chartAt E (1 : G)
  let s := e 1
  have h₁ : (1 : G) ∈ e.source := mem_chart_source E _
  have h₀ : s ∈ e.target := e.map_source h₁
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have he (v : E) : gaugeForm E (⇑e.symm) s v = v := by
    have hj : D E E (⇑e.symm) s = ContinuousLinearMap.id ℝ E := by
      have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := (1 : G))
      rw [show Set.range 𝓘(ℝ,E) = Set.univ from Set.range_id, mfderivWithin_univ] at h
      exact h
    rw [gaugeForm_apply, hj, show e.symm s = 1 from e.left_inv h₁, inv_one,
      show (fun h : G => 1 * h) = id by funext h; exact one_mul h]
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ,E)) (x := (1 : G))) v
  let T := D E V π 1
  let W : E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E V ℝ).flip T |>.comp ((cocycleBilinear (val η (π 1))).comp T)
  obtain ⟨hζ,hc⟩ := smooth_closed_plot hs hd e.open_target (hp.comp_contMDiffOn hg)
  refine gauge_cocycle (hg.contMDiffAt (e.open_target.mem_nhds h₀)) he W
    (fun u v => Coupling.swap_two (val η (π 1)) (T u) (T v)) _
    ((hζ.contDiffAt (e.open_target.mem_nhds h₀)).differentiableAt (by simp)) (hc s h₀) ?_ a b c
  filter_upwards [e.open_target.eventually_mem h₀] with t ht
  intro v w
  have hv (u : E) : D E V (π ∘ e.symm) t u =
      D E V π (e.symm t) (D E E (⇑e.symm) t u) :=
    DFunLike.congr_fun (mfderiv_comp t (hp.mdifferentiable (by simp) _)
      ((hg.contMDiffAt (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp))) u
  refine (val_pull (π ∘ e.symm) η t v w).trans ?_
  rw [hv, hv]
  exact (orbit_transport η π hp hi (e.symm t) (D E E (⇑e.symm) t v) (D E E (⇑e.symm) t w)).symm

end NonlinearBKNMorphism.ChernLu.Normal
