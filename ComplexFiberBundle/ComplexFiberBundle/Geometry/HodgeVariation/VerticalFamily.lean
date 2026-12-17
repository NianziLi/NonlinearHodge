import ComplexFiberBundle.Geometry.HodgeVariation.VerticalProduct
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySard
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B G E Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (D : HilbertDeformation (𝕜 := ℂ) G E Y) (C : B →L[ℂ] Y)

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {R : B × E → Y} {A : G × (B × E) → E}

omit [CompleteSpace B] in
theorem eventually_coordinates {n : ℕ}
    (e : Coord n ≃L[ℂ] (B × D.Harmonic))
    (P : SolutionProduct 1 (vertical A) (fun z => R z = 0) 0 (tangent D C))
    (hid : ∀ᶠ p in 𝓝 (0 : B × E), A (0,p) = p.2) :
    ∀ᶠ z in 𝓝 (0 : Coord n), DifferentiableAt ℂ (P.sectionMap ∘ e) z ∧
      R (P.sectionMap (e z)) = 0 := by
  have hs : Tendsto P.sectionMap (𝓝 0) (𝓝 0) := by
    simpa only [P.section_at] using P.section_smooth.continuousAt.tendsto
  have hj : Tendsto (fun z => ((0 : G),z)) (𝓝 (0 : B × D.Harmonic)) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (e.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [he.eventually (P.section_smooth.eventually (by simp)),
    he.eventually (hj.eventually P.parametrizes),he.eventually (hs.eventually hid)] with z hz he' hi
  have hact : vertical A (0,P.sectionMap (e z)) = P.sectionMap (e z) := Prod.ext rfl hi
  exact ⟨(hz.differentiableAt one_ne_zero).comp z e.differentiableAt,
    (congrArg R hact.symm).trans he'.1⟩

/-- A single open family on base and harmonic coordinates works for all
reduced parameter germs. No family on the ambient open parameter space is
postulated. Only the original coefficients have ambient representatives. -/
theorem open_family [FiniteDimensional ℂ B] [FiniteDimensional ℂ D.Harmonic]
    (h : VerticalEquation D C R A) :
    ∃ (n : ℕ) (U : Set (Coord n)) (ho : IsOpen U) (_ : (0 : Coord n) ∈ U)
      (s : Coord n → B × E),
      s 0 = 0 ∧ (∀ z ∈ U, DifferentiableAt ℂ s z ∧ R (s z) = 0) ∧
      ∀ (T : Parameter) (t : T.Pts) (v : T.Pts → B × E),
        v t = 0 → ParamAt T v t → (∀ᶠ y in 𝓝 t, R (v y) = 0) →
          ∃ (k : T.Pts → (openParam U ho).Pts) (g : T.Pts → G),
            (k t).val = 0 ∧ g t = 0 ∧ ParamAt T (fun y => (k y).val) t ∧ ParamAt T g t ∧
            ∀ᶠ y in 𝓝 t,
              (s (k y).val).1 = (v y).1 ∧ vertical A (g y,s (k y).val) = v y := by
  classical
  obtain ⟨P,_⟩ := relative_product D C h
  let n := Module.finrank ℂ (B × D.Harmonic)
  let e : Coord n ≃L[ℂ] B × D.Harmonic :=
    (Module.finBasis ℂ (B × D.Harmonic)).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨U,hU,ho,h₀⟩ := _root_.mem_nhds_iff.mp (eventually_coordinates D C e P h.identity)
  refine ⟨n,U,ho,h₀,P.sectionMap ∘ e,by simp [P.section_at],fun _ hz => hU hz,?_⟩
  intro T t v hv ha he
  obtain ⟨u,du,eu⟩ := ha
  have hu : u t.val = 0 := eu.self_of_nhds.trans hv
  have tu : Tendsto u (𝓝 t.val) (𝓝 0) := by
    simpa only [hu] using du.self_of_nhds.continuousAt.tendsto
  let f := P.coordinates ∘ u
  have df : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ f z := by
    filter_upwards [du,tu.eventually (P.coordinates_smooth.eventually (by simp))] with z dz cz
    exact (cz.differentiableAt one_ne_zero).comp z dz
  have hf : f t.val = 0 := by simp [f,hu,P.coordinates_at]
  let l := fun z => e.symm (f z).2
  have dl : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ l z :=
    df.mono fun z dz => e.symm.differentiableAt.comp z dz.snd
  have hl : l t.val = 0 := by simp [l,hf]
  let k : T.Pts → (openParam U ho).Pts :=
    fun y => if hz : l y.val ∈ U then ⟨l y.val,hz⟩ else ⟨0,h₀⟩
  have ek : ∀ᶠ y in 𝓝 t, (k y).val = l y.val := by
    have ct : ContinuousAt (fun p : T.Pts => p.val) t := continuous_subtype_val.continuousAt
    have hl' : l t.val ∈ U := hl.symm ▸ h₀
    filter_upwards [ct.eventually (dl.self_of_nhds.continuousAt.eventually
      (ho.mem_nhds hl'))] with y hy
    simp only [k,dite_eq_left (show l y.val ∈ U from hy)]
    rfl
  refine ⟨k,fun y => (f y.val).1,ek.self_of_nhds.trans hl,congrArg Prod.fst hf,
    ⟨l,dl,ek.mono fun _ h => h.symm⟩,
    ⟨fun z => (f z).1,df.mono fun _ d => d.fst,Eventually.of_forall fun _ => rfl⟩,?_⟩
  have ct : ContinuousAt (fun p : T.Pts => p.val) t := continuous_subtype_val.continuousAt
  filter_upwards [ct.eventually (tu.eventually P.covers),ek,eu,he] with y hy hk hy' hy''
  have hw : vertical A ((f y.val).1,(P.sectionMap ∘ e) (k y).val) = v y := by
    rw [hk]
    simp only [Function.comp_apply,l,ContinuousLinearEquiv.apply_symm_apply]
    exact (hy (hy'.symm ▸ hy'')).trans hy'
  have hf' := congrArg Prod.fst hw
  exact ⟨hf',hw⟩

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
