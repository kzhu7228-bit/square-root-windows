$ErrorActionPreference = 'Stop'
Set-Location -LiteralPath $PSScriptRoot
$env:Path = "$HOME\.elan\bin;$env:Path"
$env:ELAN_NO_OVERRIDE_NOTICE = '1'
$build = '.lake/build/lib/lean'
New-Item -ItemType Directory -Force $build | Out-Null
$log = 'Verification.txt'
lean --version | Set-Content $log
if ($LASTEXITCODE) {throw 'Cannot start Lean'}
(Get-Content lake-manifest.json -Raw | ConvertFrom-Json).packages | Where-Object name -eq 'mathlib' | ForEach-Object { "Mathlib $($_.rev)" } | Add-Content $log
foreach ($name in 'Research','Unit','Complete','Sharper') {
    $file = "$name.lean"
    $hash = (Get-FileHash $file -Algorithm SHA256).Hash
    "Checking $file  SHA256 $hash" | Tee-Object -FilePath $log -Append
    lake env lean -DwarningAsError=true -o "$build/$name.olean" $file 2>&1 | Tee-Object -FilePath $log -Append
    if ($LASTEXITCODE) { throw "Failed: $file" }
}
if (Select-String -Path $log -Pattern 'sorryAx') {throw 'Incomplete proof'}
if (!(Select-String -Path $log -SimpleMatch "'RootSums.main' depends on axioms: [propext, Classical.choice, Quot.sound]")) {throw 'Check axioms'}
'PASS: RootSums.main, RootSums.subpowerGap and RootSums.transferError' | Tee-Object -FilePath $log -Append

