import ComplexFiberBundle.Geometry.ChernConnections.PrincipalChernData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IB" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "ISY" => (ModelWithCorners.prod IB IY)

private theorem alongReduction {Z : ComplexManifold.{0}} {g : P.carrier → Z.carrier}
    {r : R} (hg : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,Z.model) g (i.inc r)) (u : D) :
    tangentD ℝ D Z.model (g ∘ i.inc) r u =
      tangentD ℂ P.model Z.model g (i.inc r) (tangentD ℝ D P.model i.inc r u) := by
  have he : tangentD ℝ D Z.model (g ∘ i.inc) r =
      ((tangentD ℂ P.model Z.model g (i.inc r)).restrictScalars ℝ).comp
        (tangentD ℝ D P.model i.inc r) := by
    unfold tangentD
    apply HasMFDerivAt.mfderiv
    refine HasMFDerivAt.comp r ?_ ((i.smooth r).mdifferentiableAt (by simp)).hasMFDerivAt
    exact ⟨hg.hasMFDerivAt.1, hg.hasMFDerivAt.2.restrictScalars ℝ⟩
  exact congrArg (fun L : D →L[ℝ] Z.model => L u) he

private theorem horizontal_reduced (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK) (r : R) (b : S.model) :
    tangentD ℝ D P.model i.inc r (AK.horizontal r b) = A.horizontal (i.inc r) b := by
  let u := AK.horizontal r b
  have hp := alongReduction (Z := S) (P := P) (i := i) (g := π.proj) (r := r)
    ((π.regularProj (i.inc r)).mdifferentiableAt (by simp)) u
  have e : π.proj ∘ i.inc = i.bundle.proj := funext i.over
  have hu : AK.form r u = 0 := AK.kills r b
  have h := A.decompose (i.inc r) (tangentD ℝ D P.model i.inc r u)
  rw [← hp, e, hA r u, hu, map_zero, map_zero, add_zero] at h
  exact (h.symm.trans (congrArg (fun t => A.horizontal (i.inc r) t) (AK.splits r b)))

theorem associated_horizontal_reduced
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (r : R) (y : Y.carrier) (b : S.model) :
    (associatedFamily Q A (Q.q (i.inc r,y))).val b =
      tangentD ℝ D X.model (fun r => Q.q (i.inc r,y)) r (AK.horizontal r b) := by
  have hi : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,P.model)
      (id : P.carrier → P.carrier) (i.inc r) := mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model)
      (fun _ : P.carrier => y) (i.inc r) := mdifferentiableAt_const
  have hg : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,X.model)
      (fun t => Q.q (t,y)) (i.inc r) :=
    (Q.holQ (i.inc r,y)).comp (i.inc r) (hi.prodMk hc)
  refine (associated_on Q A (i.inc r) y b).trans ?_
  rw [← horizontal_reduced A AK hA r b]
  exact (alongReduction (i := i) (P := P) (Z := X) (g := fun t => Q.q (t,y)) hg
    (AK.horizontal r b)).symm

private theorem chartOfSection (F : ReducedFrame Q i)
    (s : S.carrier) (hs : s ∈ F.chart.base) (y : Y.carrier) :
    F.chart.map (Q.q (i.inc (F.σ s),y)) = (s,y) := by
  rw [← F.inv s hs y]
  exact F.chart.map.right_inv ((F.chart.target_iff (s,y)).mpr hs)

private theorem sectionDerivative (F : ReducedFrame Q i)
    (s : S.carrier) (hs : s ∈ F.chart.base) (b : S.model) :
    tangentD ℝ D S.model i.bundle.proj (F.σ s) (tangentD ℝ S.model D F.σ s b) = b := by
  have hσ := (F.smooth.contMDiffAt (F.open_base.mem_nhds hs)).mdifferentiableAt (by simp)
  have hp := (i.bundle.regularProj (F.σ s)).mdifferentiableAt (by simp)
  have eq : i.bundle.proj ∘ F.σ =ᶠ[𝓝 s] id := by
    filter_upwards [F.open_base.mem_nhds hs] with t ht
    exact F.section_eq t ht
  have h := eq.mfderiv_eq (I := IB) (I' := IB)
  rw [mfderiv_comp s hp hσ, mfderiv_id] at h
  exact congrArg (fun L : S.model →L[ℝ] S.model => L b) h

private theorem chartDerivative (F : ReducedFrame Q i)
    (s : S.carrier) (hs : s ∈ F.chart.base) (y : Y.carrier) (b : S.model)
    (T : R → S.carrier × Y.carrier)
    (ht : MDifferentiableAt 𝓘(ℝ,D) ISY T (F.σ s))
    (he : ∀ t ∈ F.chart.base, T (F.σ t) = (t,y)) :
    mfderiv 𝓘(ℝ,D) ISY T (F.σ s) (tangentD ℝ S.model D F.σ s b) = (b,0) := by
  have hσ := (F.smooth.contMDiffAt (F.open_base.mem_nhds hs)).mdifferentiableAt (by simp)
  have eq : T ∘ F.σ =ᶠ[𝓝 s] fun t => (id t,y) := by
    filter_upwards [F.open_base.mem_nhds hs] with t hh
    exact he t hh
  have hi : MDifferentiableAt IB IB (id : S.carrier → S.carrier) s := mdifferentiableAt_id
  have hc : MDifferentiableAt IB IY (fun _ : S.carrier => y) s := mdifferentiableAt_const
  have h := eq.mfderiv_eq (I := IB) (I' := ISY)
  rw [mfderiv_comp s ht hσ, mfderiv_prodMk hi hc, mfderiv_id, mfderiv_const] at h
  exact congrArg (fun L : S.model →L[ℝ] S.model × Y.model => L b) h

private theorem orbitDerivative (F : ReducedFrame Q i)
    (s : S.carrier) (hs : s ∈ F.chart.base) (y : Y.carrier) (ξ : K)
    (T : R → S.carrier × Y.carrier)
    (ht : MDifferentiableAt 𝓘(ℝ,D) ISY T (F.σ s))
    (he : ∀ t, T t = F.chart.map (Q.q (i.inc t,y))) :
    mfderiv 𝓘(ℝ,D) ISY T (F.σ s)
      (tangentD ℝ K D (fun k : J => i.bundle.act (F.σ s,k)) 1 ξ) =
      (0,tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1 ξ) := by
  let orb := fun k : J => i.bundle.act (F.σ s,k)
  have h1 : orb 1 = F.σ s := i.bundle.rightOne _
  have hid : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,K) (id : J → J) 1 := mdifferentiableAt_id
  have hconst : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,D) (fun _ : J => F.σ s) 1 :=
    mdifferentiableAt_const
  have horb : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,D) orb 1 :=
    ((i.bundle.regularAct (F.σ s,1)).mdifferentiableAt (by simp)).comp 1 (hconst.prodMk hid)
  have hte : MDifferentiableAt 𝓘(ℝ,D) ISY T (orb 1) := h1.symm ▸ ht
  have eq : T ∘ orb = fun k : J => (s,C.hom k • y) := by
    funext k
    rw [Function.comp_apply, he, show i.inc (orb k) = π.act (i.inc (F.σ s),C.hom k)
      from i.intertwines _ _]
    have heq := (Q.orbits (i.inc (F.σ s)) (C.hom k • y)
      (π.act (i.inc (F.σ s),C.hom k)) y).mpr ⟨C.hom k,rfl,rfl⟩
    rw [← heq, chartOfSection F s hs]
  have h := hte.comp 1 horb
  rw [eq] at h
  have hy : MDifferentiableAt 𝓘(ℝ,K) IY (fun k : J => C.hom k • y) 1 := h.snd
  have hc : MDifferentiableAt 𝓘(ℝ,K) IB (fun _ : J => s) 1 := mdifferentiableAt_const
  have hd := mfderiv_comp 1 hte horb
  rw [eq, mfderiv_prodMk hc hy, mfderiv_const, h1] at hd
  exact congrArg (fun L : K →L[ℝ] S.model × Y.model => L ξ) hd.symm

private theorem reducedCoordinatesAtSection (F : ReducedFrame Q i)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (s : S.carrier) (hs : s ∈ F.chart.base)
    (y : Y.carrier) (b : S.model) :
    mfderiv IX ISY F.chart.map (Q.q (i.inc (F.σ s),y))
        ((associatedFamily Q A (Q.q (i.inc (F.σ s),y))).val b) =
      (b,tauK C Y (AK.form (F.σ s) (tangentD ℝ S.model D F.σ s b)) y) := by
  let g := fun r : R => Q.q (i.inc r,y)
  let T := F.chart.map ∘ g
  have hh : g (F.σ s) ∈ F.chart.map.source := by
    apply (F.chart.source_iff _).mpr
    rw [show Q.f (g (F.σ s)) = s from (Q.over _ _).trans
      ((i.over _).trans (F.section_eq s hs))]
    exact hs
  have hΦ := F.chart.differentiableAt hh
  have hc : MDifferentiableAt 𝓘(ℝ,D) IY (fun _ : R => y) (F.σ s) := mdifferentiableAt_const
  have hg : MDifferentiableAt 𝓘(ℝ,D) IX g (F.σ s) :=
    ((Q.smoothQ (i.inc (F.σ s),y)).mdifferentiableAt (by simp)).comp (F.σ s)
      (((i.smooth _).mdifferentiableAt (by simp)).prodMk hc)
  have ht : MDifferentiableAt 𝓘(ℝ,D) ISY T (F.σ s) := hΦ.comp _ hg
  let u := tangentD ℝ S.model D F.σ s b
  let ξ := AK.form (F.σ s) u
  have hd := AK.decompose (F.σ s) u
  rw [show tangentD ℝ D S.model i.bundle.proj (F.σ s) u = b
      from sectionDerivative F s hs b] at hd
  let L : D →L[ℝ] S.model × Y.model := mfderiv 𝓘(ℝ,D) ISY T (F.σ s)
  have hL := congrArg L hd
  have hn := chartDerivative F s hs y b T ht (fun t h => chartOfSection F t h y)
  have hv := orbitDerivative F s hs y ξ T ht (fun _ => rfl)
  have hcoord : L (AK.horizontal (F.σ s) b) = (b,tauK C Y ξ y) := by
    rw [map_add] at hL
    rw [eq_sub_of_add_eq hL]
    exact (congrArg₂ (fun v w : S.model × Y.model => v - w) hn hv).trans (by
      change ((b,(0 : Y.model)) - (0,tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1 ξ) :
        S.model × Y.model) = (b,-tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1 ξ)
      exact Prod.ext (sub_zero b) (zero_sub _))
  rw [associated_horizontal_reduced Q A AK hA]
  have hm : L = (mfderiv IX ISY F.chart.map (g (F.σ s))).comp
      (tangentD ℝ D X.model g (F.σ s)) := mfderiv_comp _ hΦ hg
  rw [hm] at hcoord
  exact hcoord

theorem ReducedFrame.associated_coordinates (F : ReducedFrame Q i)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (x : X.carrier) (hx : x ∈ F.chart.map.source) (b : S.model) :
    mfderiv IX ISY F.chart.map x ((associatedFamily Q A x).val b) =
      (b,tauK C Y (AK.form (F.σ (Q.f x)) (tangentD ℝ S.model D F.σ (Q.f x) b))
        (F.chart.map x).2) := by
  have hs := (F.chart.source_iff x).mp hx
  have h := reducedCoordinatesAtSection F A AK hA (Q.f x) hs (F.chart.map x).2 b
  have eq : Q.q (i.inc (F.σ (Q.f x)),(F.chart.map x).2) = x := by
    rw [← F.inv _ hs, ← F.chart.over _ hx]
    exact F.chart.map.left_inv hx
  rw [eq] at h
  exact h

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
